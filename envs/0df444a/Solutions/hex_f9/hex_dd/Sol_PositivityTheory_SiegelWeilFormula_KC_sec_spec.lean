-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KC.sec_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:47:49.184293+00:00
-- url     : https://prove2.me/submissions/934587d8-785d-4363-9ab0-206bcf5771f0

import Definitions.hex_f9.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_Imports
import Definitions.hex_33.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicIntertwine
import Definitions.hex_b8.hex_7f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_ChiWPf
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_3d.hex_f2.Thm_PositivityTheory_SiegelWeilFormula_Place_exists_sec
import Theorems.hex_14.hex_19.Thm_PositivityTheory_SiegelWeilFormula_SD_cm
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.KC
variable (d : SD σ)
namespace PositivityTheory.SiegelWeilFormula.KC
theorem _root_.solution : Continuous (sec d) ∧ (∀ x w, piInf (d.B.emb w) (sec d x) = x w) ∧ (∀ x, finOne F • sec d x = 0) ∧
    (∀ x y, sec d (x + y) = sec d x + sec d y) ∧ (∀ x y, sec d (x * y) = sec d x * sec d y) :=
  (Place.exists_sec d.cm d.B.emb).choose_spec
end PositivityTheory.SiegelWeilFormula.KC
