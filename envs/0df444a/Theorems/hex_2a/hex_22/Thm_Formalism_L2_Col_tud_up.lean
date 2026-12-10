-- Prove2me | Theorems.hex_2a.hex_22.Thm_Formalism_L2_Col_tud_up
-- name    : Formalism.L2.Col.tud_up
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:49:46.829482+00:00
-- url     : https://prove2.me/theorems/2a228181-7791-577e-8c16-6dac4e682754
-- title:
--   Col: tud up
-- statement:
--   The Col construction uses the tud up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDn.lean#L116-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDn.lean#L116-L169

import Definitions.hex_04.hex_d2.Def_Formalism_LocalToGlobal_Columns_TiedUpDnB
import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
  (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
  (u : Pr.Word) (i : ℕ) (c₀ : DiaG X.E (Pr.vT u)) (hS : DecoPtSurj hc (R.N i) (Pr.vT u) Pr.vGs)
set_option maxHeartbeats 1000000

theorem Formalism.L2.Col.tud_up (Q : StepCrd Pr σ₀ (R.N i) fun c : StCl W Λ u i => (tudR W Λ u i c).1.L)
    (eY : FrS X σ₀ (R.N i) ≃ Frames (gramC Q.J Q.emb)) (hW : ∀ s, (eY s).1 = s.1) (P : Pr.vT u) (c : StCl W Λ u i)
    (z : ↥(dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat c)))
    (hz : (tudR W Λ u i c).fv P (tiePr hc hPr σ₀ u (tudR W Λ u i) Q P c z) = 1) :
    ∃ (γ : UJ (hc.sig : X.E →+* X.E) Q.J) (η : UPts hc.sig Q.J (FiniteAdeleRing (𝓞 X.F) X.F))
      (κ : (tudK W Λ hc hX hPr σ₀ u i c₀ hS Q).lev.U),
      (∀ v', v' ≠ (tieEV hc hX hPr u P).1 → bc (prV (E := X.E) v') η.1 = 1) ∧
      bc (inclE (F := X.F) (FiniteAdeleRing (𝓞 X.F) X.F)) γ.1 *
          ((tudK W Λ hc hX hPr σ₀ u i c₀ hS Q).y (tudUp W Λ hc hPr σ₀ u i Q P c z)).1 =
        ((tudK W Λ hc hX hPr σ₀ u i c₀ hS Q).y c).1 * η.1 * κ.1 ∧
      Formalism.HermitianLatticesTheory.localization₂ (RingHom.ker (Ideal.Quotient.mk P.1.asIdeal)) (Formalism.L2.Forms.mulLat γ.1.1 (Q.lat (tudUp W Λ hc hPr σ₀ u i Q P c z))) =
        Formalism.HermitianLatticesTheory.localization₂ (RingHom.ker (Ideal.Quotient.mk P.1.asIdeal)) (dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat c)) ∧
      Formalism.HermitianLatticesTheory.localization₂ (RingHom.ker (Ideal.Quotient.mk P.1.asIdeal))
                (Formalism.L2.Forms.mulLat γ.1.1 (dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat (tudUp W Λ hc hPr σ₀ u i Q P c z)))) =
        Formalism.HermitianLatticesTheory.localization₂ (RingHom.ker (Ideal.Quotient.mk P.1.asIdeal)) (dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat c) ⊔
          Submodule.span (𝓞 X.E) {((Pr.T u : ℕ) : X.E)⁻¹ • z.1}) ∧
      (∀ (x : ↥(dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat (tudUp W Λ hc hPr σ₀ u i Q P c z))))
        (hx : ((Pr.T u : ℕ) : 𝓞 X.E) • (γ.1.1 *ᵥ x.1) ∈ dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat c)),
        (tudR W Λ u i (tudUp W Λ hc hPr σ₀ u i Q P c z)).fv P
            (tiePr hc hPr σ₀ u (tudR W Λ u i) Q P (tudUp W Λ hc hPr σ₀ u i Q P c z) x) =
          (tudR W Λ u i c).fv P (tiePr hc hPr σ₀ u (tudR W Λ u i) Q P c ⟨_, hx⟩)) ∧
      ∀ (h : FrS X σ₀ (R.N i) → ℂ) s s', IsTr (atInf Q.emb γ.1.1) (eY s') (eY s) →
        (stepEv W Λ σ₀ hσ u i).trPt ((tudR W Λ u i c).upL P (Pr.T u : 𝓞 X.E)
            (tiePr hc hPr σ₀ u (tudR W Λ u i) Q P c z)) h s =
          ((((tudK W Λ hc hX hPr σ₀ u i c₀ hS Q).lev.chi κ)⁻¹ : ℂˣ) : ℂ) * h s' := by sorry
