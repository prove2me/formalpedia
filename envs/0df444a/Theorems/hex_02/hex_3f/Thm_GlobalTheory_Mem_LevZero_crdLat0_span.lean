-- Prove2me | Theorems.hex_02.hex_3f.Thm_GlobalTheory_Mem_LevZero_crdLat0_span
-- name    : GlobalTheory.Mem.LevZero.crdLat0_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:41:40.672015+00:00
-- url     : https://prove2.me/theorems/023f53b2-c2ef-52e2-853f-2755513d6cbe
-- title:
--   Lev Zero: crd Lat0 span
-- statement:
--   The Lev Zero construction uses the crd Lat0 span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColumnLevelOfStepZeroFormsLevelTrueColumns.lean#L192-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColumnLevelOfStepZeroFormsLevelTrueColumns.lean#L192-L197

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_2d.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitIntPI
import Definitions.hex_f0.hex_50.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SelfDualPI
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_1d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnLevelOfStepZeroFormsLevelTrueColumns
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LevZero
open scoped TensorProduct

theorem GlobalTheory.Mem.LevZero.crdLat0_span (D : D7) (u : D.what₂.Word) (c : (D.mem u).C.cls 0) :
    Submodule.span D.host.E (D.sp.crdLat0 (D.clsLat u 0 c) : Set (Fin D.R.k → D.host.E)) = ⊤ := by sorry
