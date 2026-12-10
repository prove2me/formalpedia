-- Prove2me | Theorems.hex_08.hex_da.Thm_Formalism_L2_Col_tam_dil
-- name    : Formalism.L2.Col.tam_dil
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T20:41:09.482016+00:00
-- url     : https://prove2.me/theorems/08da8992-640c-5bff-b423-7c15a6521b8b
-- title:
--   Col: tam dil
-- statement:
--   The Col construction uses the tam dil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvB.lean#L327-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvB.lean#L327-L348

import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Definitions.hex_13.hex_1b.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneAtT
import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
import Theorems.hex_5e.hex_9d.Thm_Formalism_L2_Col_Deco_IsDnA_dia1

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
  (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word) (i : ℕ)
variable (Q : StepCrd Pr σ₀ (R.N i) fun c : StCl W Λ u i => (tudR W Λ u i c).1.L)

theorem Formalism.L2.Col.tam_dil (P : Pr.vT u) (a : (𝓞 X.E ⧸ P.1.asIdeal)ˣ) (c : StCl W Λ u i) :
    Formalism.L2.Forms.mulLat (tamG hc Q (tamMv W Λ u i ((tudR W Λ u i c).dia1 P a))).1.1 (Q.lat (tamDil W Λ u i P a c)) = Q.lat c ∧
      (∀ (x : ↥(dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat (tamDil W Λ u i P a c))))
        (hx : (tamG hc Q (tamMv W Λ u i ((tudR W Λ u i c).dia1 P a))).1.1 *ᵥ x.1 ∈ dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat c)),
        (tudR W Λ u i (tamDil W Λ u i P a c)).fv P (tiePr hc hPr σ₀ u (tudR W Λ u i) Q P (tamDil W Λ u i P a c) x) =
          a.1 * (tudR W Λ u i c).fv P (tiePr hc hPr σ₀ u (tudR W Λ u i) Q P c ⟨_, hx⟩)) ∧
      ∀ P' : Pr.vT u, P' ≠ P → ∀ (x : ↥(dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat (tamDil W Λ u i P a c))))
        (hx : (tamG hc Q (tamMv W Λ u i ((tudR W Λ u i c).dia1 P a))).1.1 *ᵥ x.1 ∈ dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat c)),
        (tudR W Λ u i (tamDil W Λ u i P a c)).fv P' (tiePr hc hPr σ₀ u (tudR W Λ u i) Q P' (tamDil W Λ u i P a c) x) =
          (tudR W Λ u i c).fv P' (tiePr hc hPr σ₀ u (tudR W Λ u i) Q P' c ⟨_, hx⟩) := by sorry
