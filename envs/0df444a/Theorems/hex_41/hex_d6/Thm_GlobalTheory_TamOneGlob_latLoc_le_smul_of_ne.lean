-- Prove2me | Theorems.hex_41.hex_d6.Thm_GlobalTheory_TamOneGlob_latLoc_le_smul_of_ne
-- name    : GlobalTheory.TamOneGlob.latLoc_le_smul_of_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:00:14.268253+00:00
-- url     : https://prove2.me/theorems/41d65f01-b78a-5e22-bbcf-2184f280410a
-- title:
--   Tam One Glob: lat Loc le smul of ne
-- statement:
--   The Tam One Glob construction uses the lat Loc le smul of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocCountEqCardCongruenceQuotient.lean#L12-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocCountEqCardCongruenceQuotient.lean#L12-L38

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_35.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCountEqCardCongruenceQuotient
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
noncomputable section
open GlobalTheory GlobalTheory.TamOneGlob
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.TamOneGlob.latLoc_le_smul_of_ne {n : ℕ} (Λ : Submodule (𝓞 E) (Fin n → E)) {u v : HeightOneSpectrum (𝓞 F)}
    (h : u ≠ v) (k : ℕ) :
    latLoc F Λ u ≤ latLoc F (((v.asIdeal ^ k).map (algebraMap (𝓞 F) (𝓞 E))) • Λ) u := by sorry
