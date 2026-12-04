-- Prove2me | Theorems.hex_15.hex_60.Thm_GlobalTheory_GeoLevel_exists_det_of_lift
-- name    : GlobalTheory.GeoLevel.exists_det_of_lift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:06:46.695901+00:00
-- url     : https://prove2.me/theorems/1560249c-c1b8-5183-bb48-60862bf66734
-- title:
--   Geo Level: exists det of lift
-- statement:
--   The Geo Level construction uses the exists det of lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetReducedBlockEqResidueDet.lean#L242-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetReducedBlockEqResidueDet.lean#L242-L254

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_c5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIdeleExistsLocalApprox
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_89.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqProdLocalComponentsApproximating
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormOneRootCongruentOddHostField
import Definitions.hex_cb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtDetRootCongOneOddEqOne
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links
  Formalism.L2.JoinChr Formalism.L2.Host Formalism.L2.DIV Formalism.IndefR.Lev
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoLevel
variable {D : D7}

theorem GlobalTheory.GeoLevel.exists_det_of_lift {V : HSp D} {β : GL (Fin V.rank) (EAf D)} {L : LevDat D.host.E ℂ V.rank} (hr : L.r = V.rank)
    {g₀ : G0 L.Pg L.r} {k : GA D V} (hk : IsLevelLift V β L g₀ k) :
    ∃ U : Formalism.L2.Herm.intAf D.host.F D.host.E, unswap D U = (finHom V k).1.det ∧
      ∀ P : L.Pg, ((Matrix.GeneralLinearGroup.det (g₀ P) : (kP P.1)ˣ) : kP P.1) = resS D.host.F P.1 U := by sorry
