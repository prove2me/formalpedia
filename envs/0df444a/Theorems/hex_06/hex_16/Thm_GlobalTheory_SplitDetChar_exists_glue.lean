-- Prove2me | Theorems.hex_06.hex_16.Thm_GlobalTheory_SplitDetChar_exists_glue
-- name    : GlobalTheory.SplitDetChar.exists_glue
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:28:39.454153+00:00
-- url     : https://prove2.me/theorems/06160fc1-03fe-508b-9c68-59d0df9fb919
-- title:
--   Split Det Char: exists glue
-- statement:
--   The Split Det Char construction uses the exists glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitCharacter.lean#L65-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitCharacter.lean#L65-L107

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_45.hex_86.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__AlgebraMapNormOfBasisOneSqrt_07cf76d090f2548e
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_4e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitDetChar
open GlobalTheory.IdemModTwo GlobalTheory.SplitIdem
set_option maxHeartbeats 1000000

theorem GlobalTheory.SplitDetChar.exists_glue (D : D7) (e : HeightOneSpectrum (𝓞 D.host.F) → Formalism.L2.Theta.AE D)
    (hee : ∀ v, e v * e v = e v) (hp : ∀ v, e v * pl D v = e v) :
    ∃ a : Formalism.L2.Theta.AE D, a * a = a ∧ infPart D a = 0 ∧ ∀ v, a * pl D v = e v := by sorry
