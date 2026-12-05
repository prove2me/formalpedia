-- Prove2me | Theorems.hex_3a.hex_85.Thm_GlobalTheory_Mem_Col2_DetSpec_val_compAt_eq
-- name    : GlobalTheory.Mem.Col2.DetSpec.val_compAt_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:43:19.929065+00:00
-- url     : https://prove2.me/theorems/3a850a06-df15-579b-95bb-3a7fef38a0a4
-- title:
--   Det Spec: val comp At eq
-- statement:
--   The Det Spec construction uses the val comp At eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValDetSubOneLt.lean#L153-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValDetSubOneLt.lean#L153-L168

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open GlobalTheory.CharValCompare (IsFr dt)
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DetSpec
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] {n : ℕ}
  {hc : Formalism.BasicNotions.CMData F E}

theorem GlobalTheory.Mem.Col2.DetSpec.val_compAt_eq {g : GL (Fin n) (AfE F E)} {a : Ideles E} (h : IsDetLift hc g a) {N : Submodule (𝓞 E) (Sp E n)}
    (hN : IsSdLat N) (hg : Formalism.L2.Herm.Carries g (stdLat E n) N) {fr : HeightOneSpectrum (𝓞 E) → Sp E n ≃ₗ[E] Sp E n}
    (hf : ∀ P, IsFr P N (fr P)) (P : HeightOneSpectrum (𝓞 E)) :
    Valued.v (compAt P a) = P.valuation E (dt (fr P)) * Valued.v (compAt (conjPrime₂ P) a) := by sorry
