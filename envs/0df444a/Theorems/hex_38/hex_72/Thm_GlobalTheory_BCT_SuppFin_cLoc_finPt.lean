-- Prove2me | Theorems.hex_38.hex_72.Thm_GlobalTheory_BCT_SuppFin_cLoc_finPt
-- name    : GlobalTheory.BCT.SuppFin.cLoc_finPt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:22:30.803244+00:00
-- url     : https://prove2.me/theorems/38721c75-4009-54fe-a26c-5c9872859f12
-- title:
--   Supp Fin: c Loc fin Pt
-- statement:
--   The Supp Fin construction uses the c Loc fin Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteRationalPointsSupportDefiniteUnitaryTestFu.lean#L81-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteRationalPointsSupportDefiniteUnitaryTestFu.lean#L81-L109

import Definitions.hex_20.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernSum
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_63.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryLocalComponentMemIntegralGLCofiniStatement
import Definitions.hex_dd.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTestFactorNeZeroOfGlobalProductNeZeroStatement
import Definitions.hex_93.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlAdicCompletionEntriesBoundedOfIsCompactStatement
import Definitions.hex_27.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormComplexEmbeddingEntryDefiniteUnitaryRationalStatement
import Definitions.hex_f3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfValuationBoundedNormLeOneStatement
import Definitions.hex_9d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRationalPointsSupportDefiniteUnitaryTestFu
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.SuppFin

theorem GlobalTheory.BCT.SuppFin.cLoc_finPt : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E) (γ : UE E n), cLoc w (finPt γ).1 = GeneralLinearGroup.map (algebraMap E (w.adicCompletion E)) γ.1 := by sorry
