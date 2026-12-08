-- Prove2me | Theorems.hex_11.hex_df.Thm_GlobalTheory_IwLineGen_hform_map
-- name    : GlobalTheory.IwLineGen.hform_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T06:04:04.428482+00:00
-- url     : https://prove2.me/theorems/11df188c-9f26-50b8-bc23-7788f5c1f13d
-- title:
--   Iw Line Gen: hform map
-- statement:
--   The Iw Line Gen construction uses the hform map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneUnitaryStabiliser.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneUnitaryStabiliser.lean#L49-L52

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInd
import Definitions.hex_f8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsParDec
import Definitions.hex_94.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIsCompactStab
import Definitions.hex_1f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EisensteinMaximalParabolicIff
import Definitions.hex_9a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMajorantFrameCompactSubgroupLe
import Definitions.hex_7b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneWittIndexStatement
import Definitions.hex_b1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneIsotropicBasisStatement
import Definitions.hex_1a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementDecompositionStatement
import Definitions.hex_b3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalOrderFiniteAdelesStatement
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleOrderBezoutStatement
import Definitions.hex_87.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualLatticeAdelicStatement
import Definitions.hex_75.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneUnitaryStabiliser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.IwLineGen
open Formalism.UG (cT UJ hform stabGL)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
omit [NumberField F] [NumberField E]

theorem GlobalTheory.IwLineGen.hform_map (R : Type) [CommRing R] [Algebra F R] {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (x y : Fin n → E) :
    hform (sigR R σ) (JR R J) (fun i => inclR R (x i)) (fun i => inclR R (y i)) =
      inclR (F := F) R (hform (σ : E →+* E) J x y) := by sorry
