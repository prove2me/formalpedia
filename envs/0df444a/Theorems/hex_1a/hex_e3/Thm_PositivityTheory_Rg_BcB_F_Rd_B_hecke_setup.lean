-- Prove2me | Theorems.hex_1a.hex_e3.Thm_PositivityTheory_Rg_BcB_F_Rd_B_hecke_setup
-- name    : PositivityTheory.Rg.BcB.F.Rd.B.hecke_setup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:31:55.727238+00:00
-- url     : https://prove2.me/theorems/1ae39391-6cae-506d-9f02-79756d1449c4
-- title:
--   B: hecke setup
-- statement:
--   The B construction uses the hecke setup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/LimitbC.lean#L18-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/LimitbC.lean#L18-L75

import Definitions.hex_ac.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LimitbLem
import Definitions.hex_42.hex_b7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LimitbC
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.SpectralAccumulation
open PositivityTheory.RgTw (Mat G)
open scoped Classical
attribute [local instance] PositivityTheory.Rg.BcB.F.borelG PositivityTheory.Rg.BcB.F.borelF borelH
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Rd PositivityTheory.Rg.BcB.F.Rd.B
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Rd
set_option maxHeartbeats 1000000

theorem PositivityTheory.Rg.BcB.F.Rd.B.hecke_setup (hFH : FinHecke) (hBO : BlockOperatorsProductAdjoint) (hFin : FinSt) {E : Type} [Field E] [NumberField E] [IsCMField E]
    (B : Block E) (K₁ : Subgroup (GL (Fin B.a) (Af E))) (K₂ : Subgroup (GL (Fin B.b) (Af E)))
    (o₁ : IsOpen (K₁ : Set (GL (Fin B.a) (Af E)))) (c₁ : IsCompact (K₁ : Set (GL (Fin B.a) (Af E))))
    (o₂ : IsOpen (K₂ : Set (GL (Fin B.b) (Af E)))) (c₂ : IsCompact (K₂ : Set (GL (Fin B.b) (Af E))))
    (t₀ : PT B) (h₀ : t₀.Ok) (cK : ℂ)
    (hcK : cK * (B.ν.real ((K₁.prod K₂ : Subgroup (Hf E B.a B.b)) : Set (Hf E B.a B.b)) : ℂ) = 1)
    (hψ₀ : ∀ x y h, t₀.ψ x y h = if x = y ∧ h ∈ (K₁.prod K₂ : Subgroup (Hf E B.a B.b)) then cK else 0)
    (Λ : Type) (tΛ : Λ → PT B) (hok : ∀ l, (tΛ l).Ok) (f : ℕ → B.I → H E B.a B.b → ℂ) (hf0 : ∀ k, f k ≠ 0)
    (hflev : ∀ k i, ∀ u ∈ (K₁.prod K₂ : Subgroup (Hf E B.a B.b)), ∀ x, f k i (x * finH u) = f k i x)
    (r : Λ → ℕ → ℂ) (r₀ : Λ → ℂ) (hr : ∀ l k, convF B.ν (tΛ l).ψ (f k) = r l k • f k)
    (hlim : ∀ l, Tendsto (r l) atTop (𝓝 (r₀ l))) :
    ∃ (hm : Λ → HeckeM E B.a B.b B.I) (lam : ℕ → HeckeM E B.a B.b B.I → ℂ) (lam₀ : HeckeM E B.a B.b B.I → ℂ),
      (∀ k, ∀ h ∈ Set.range hm, heckeAct h (f k) = lam k h • f k) ∧
      (∀ h ∈ Set.range hm, Tendsto (fun k => lam k h) atTop (𝓝 (lam₀ h))) ∧
      ∀ l (F : B.I → H E B.a B.b → ℂ),
        (∀ i, ∀ u ∈ (K₁.prod K₂ : Subgroup (Hf E B.a B.b)), ∀ x, F i (x * finH u) = F i x) →
        heckeAct (hm l) F = convF B.ν (tΛ l).ψ F ∧ lam₀ (hm l) = r₀ l := by sorry
