-- Prove2me | Theorems.hex_0e.hex_96.Thm_GlobalTheory_ShFam_DatOf_exists_datum
-- name    : GlobalTheory.ShFam.DatOf.exists_datum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T07:12:51.067407+00:00
-- url     : https://prove2.me/theorems/0e96d405-87c0-54f9-b344-17607e7cdc16
-- title:
--   Dat Of: exists datum
-- statement:
--   The Dat Of construction uses the exists datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSmulMemBase.lean#L582-L617
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSmulMemBase.lean#L582-L617

import Mathlib
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_82.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmulMemBase
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_d2.hex_83.Thm_GlobalTheory_CM_CyclotomicTwentyEight_exists_datum
import Theorems.hex_3a.hex_61.Thm_GlobalTheory_CM_LatModel_exists_datum
import Theorems.hex_00.hex_22.Thm_GlobalTheory_CM_SelfDualDatum_exists_datum
import Theorems.hex_35.hex_23.Thm_GlobalTheory_KeyKa_ConnFamTest_exists_datum
import Theorems.hex_1e.hex_58.Thm_GlobalTheory_PeriodDatum_exists_datum
import Theorems.hex_b0.hex_f4.Thm_GlobalTheory_PrincipalDatum_exists_datum
import Theorems.hex_b9.hex_92.Thm_GlobalTheory_ShFam_Amb_exists_datum
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.DatOf
open NumberField Formalism.BasicNotions Formalism.L2.Pj Formalism.L2.Pj.DatLin
open scoped TensorProduct Pointwise nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local semireducible] coord

theorem GlobalTheory.ShFam.DatOf.exists_datum (D : D7) (A : Amb D) (S : HSpace D.host.E) (p q : ℕ) (hok : S.SigOK)
    (hpq : ∀ τ ∈ cmTypeOfSqrt D, S.sig τ = (p, q)) (hr : S.rank = p + q) :
    ∃ Dw : Datum A.H, IsDatOf S Dw ∧ Dw.p = p ∧ Dw.q = q := by sorry
