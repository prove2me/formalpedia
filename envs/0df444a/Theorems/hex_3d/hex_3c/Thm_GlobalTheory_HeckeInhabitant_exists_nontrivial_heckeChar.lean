-- Prove2me | Theorems.hex_3d.hex_3c.Thm_GlobalTheory_HeckeInhabitant_exists_nontrivial_heckeChar
-- name    : GlobalTheory.HeckeInhabitant.exists_nontrivial_heckeChar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:04:13.359537+00:00
-- url     : https://prove2.me/theorems/3d3c3b31-33f2-52fb-a183-da7c3775e46d
-- title:
--   Hecke Inhabitant: exists nontrivial hecke Char
-- statement:
--   The Hecke Inhabitant construction uses the exists nontrivial hecke Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsNontrivialHeckeChar.lean#L354-L400
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsNontrivialHeckeChar.lean#L354-L400

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
import Definitions.hex_b4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTensorFiniteAdeleEquiv
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryCharOfOpenSubgroupAndHom
import Definitions.hex_f9.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNontrivialHeckeChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.ThmBIn NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeInhabitant

theorem GlobalTheory.HeckeInhabitant.exists_nontrivial_heckeChar : ∃ (F E : Type) (_ : Field F) (_ : NumberField F) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (σ : E →ₐ[F] E), IsCMExt F E σ ∧ ∃ χ : (AE F E)ˣ →* Circle, IsHeckeChar F E χ ∧ (∀ a : (AF F)ˣ, χ (idF F E a) = 1) ∧ χ ≠ 1 ∧ ∃ P : HeightOneSpectrum (𝓞 E), chiAt σ χ P ≠ 0 ∧ chiAt σ χ P ≠ 1 := by sorry
