-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_source_reverse_unstopped_splice_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:29:15.647586+00:00
-- url     : https://prove2.me/submissions/be528702-4373-4cda-8844-d7afcc9f257b

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IsLUB
import Mathlib.Probability.Martingale.Basic
import Theorems.hex_68.hex_6f.Thm_Kyprianou_Ch10_LampertiRepair_original_csbp_common_inverse_operational_exponential_martingale_test
import Theorems.hex_49.hex_65.Thm_Kyprianou_Ch10_LampertiRepair_actual_source_reverse_common_splice_data
import Theorems.hex_b6.hex_83.Thm_Kyprianou_Ch10_LampertiRepair_actual_normalized_reverse_splice_has_compensated_law
import Theorems.hex_fd.hex_66.Thm_Kyprianou_Ch10_LampertiRepair_compensated_path_matches_genuine_killed_driver

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω ξ η Γ : Type} [m : MeasurableSpace Ω] [MeasurableSpace ξ]
    [Nonempty ξ] [MeasurableSpace η] [MeasurableSpace Γ]
    (Y : CSBPRaw Ω) (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T)
    (X : Levy.PositiveJumpPaths ξ) (hX : Levy.HasLevyLaw X)
    (hXJ : Measurable (fun u : Time × ξ => X.path u.1 u.2))
    (ζ : ξ → Mass) (hζ : Measurable ζ)
    (hExp : HasKilledLaplaceExponent X ζ T) (hI : IndependentKilling X ζ)
    (hK : Killing.HasExponentialKilling (X.law 0) ζ T.killing)
    (D : Levy.PositiveJumpPaths η) (hD : Levy.HasLevyLaw D)
    (Q : Measure Γ) [IsProbabilityMeasure Q] (κ : Γ → Mass) (hκ : Measurable κ)
    (hKill : Killing.HasExponentialKilling Q κ T.killing)
    (hRaw : ∀ d q : Time,
      (∫⁻ w, ENNReal.ofReal (Real.exp (-((q : ℝ) * D.path d w))) ∂D.law 0) =
        ENNReal.ofReal (Real.exp ((d : ℝ) * (Mechanism.psi T q + (T.killing : ℝ)))))
    (x : Time) (hx : 0 < x) :
    ∃ (V : Time → Ω → Mass) (L L₀ : Ω → Mass) (Z : Ω → Bool),
      let W (t : Time) (p : Ω × ξ) :=
        if L₀ p.1 < (t : Mass) then
          let d := t - (L₀ p.1).toNNReal
          encodeKilled (Killing.atLifetime X.path ζ d p.2)
        else
          if V t p.1 = ⊤ then ((0,1) : ℝ × ℝ) else ((V t p.1).toReal,0)
      Measurable (fun u : Time × Ω => V u.1 u.2) ∧
      Measurable (fun u : Time × (Ω × ξ) => W u.1 u.2) ∧
      (∀ w, L₀ w = if Z w then L w else ⊤) ∧
      (∀ w (t : Time), (t : Mass) < L w → V t w ≠ 0 ∧ V t w ≠ ⊤) ∧
      (∀ w (t : Time), L w ≤ (t : Mass) → V t w = if Z w then 0 else ⊤) ∧
      (∀ᵐ w ∂Y.law x,
        (∀ t : Time,
          let a := Clock.inverse (Clock.occupation Y.process w) (t : Mass)
          V t w = if a = ⊤ then 0 else Y.process a.toNNReal w) ∧
        let e := sInf {t : Mass | t ≠ ⊤ ∧ (Y.process t.toNNReal w = 0 ∨ Y.process t.toNNReal w = ⊤)}
        L w = (if e = ⊤ then Progeny.total Y.process w else Clock.occupation Y.process w e.toNNReal) ∧
        (Z w = true ↔ ¬ (e ≠ ⊤ ∧ Y.process e.toNNReal w = ⊤))) ∧
      ((Y.law x).prod (X.law 0)).map (fun p t => W t p) =
        ((D.law (x : ℝ)).prod Q).map (fun p (t : Time) =>
          if (t : Mass) < κ p.2 then (D.path t p.1,0) else (0,1)) := by
  let P := Y.law x
  letI : IsProbabilityMeasure P := Y.probability x
  letI := X.probability 0
  obtain ⟨F,θ,hθ,hF,hEq,hMono,hNorm⟩ :=
    Kyprianou.Ch10.LampertiRepair.original_csbp_common_inverse_operational_exponential_martingale_test Y hB hM hY T hID x
  obtain ⟨G,V,V',L,L₀,Z,hV,hL₀,hV',hVers,hInit,hCl,hPre,hPost,hZero,hCem,hPast,hOriginal,hOrig⟩ :=
    Kyprianou.Ch10.LampertiRepair.actual_source_reverse_common_splice_data Y hB hM hY T hID x hx F hF θ hθ hEq hMono hNorm
  let W (t : Time) (p : Ω × ξ) := if L₀ p.1 < (t : Mass) then
    encodeKilled (Killing.atLifetime X.path ζ (t-(L₀ p.1).toNNReal) p.2)
    else if V t p.1 = ⊤ then ((0,1) : ℝ × ℝ) else ((V t p.1).toReal,0)
  obtain ⟨hW,hMark,hSurv,hWork⟩ := Kyprianou.Ch10.LampertiRepair.actual_normalized_reverse_splice_has_compensated_law P G
    V V' hV hV' hVers L L₀ Z hL₀ hCl (fun w t _ h => hPost w t h)
    hZero hCem hPast X hX hXJ ζ hζ T hExp hI hK hOrig
  refine ⟨V,L,L₀,Z,hV,hW,hCl,hPre,hPost,hOriginal,?_⟩
  have hStart : ∀ᵐ p ∂(P.prod (X.law 0)), W 0 p = ((x : ℝ),0) :=
    Filter.Eventually.of_forall fun p => by simp [W,hInit,ENNReal.coe_ne_top]
  exact Kyprianou.Ch10.LampertiRepair.compensated_path_matches_genuine_killed_driver (P.prod (X.law 0)) W hW hMark hSurv
    X ζ hζ T hExp D hD Q κ hκ hKill hRaw (x : ℝ) hStart hWork
