-- Prove2me | solution 1 for GlobalTheory.SeeSaw.TwLev.GlueApprox.valued_nat_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:14:50.516416+00:00
-- url     : https://prove2.me/submissions/b6c782b3-2091-4aa4-b374-7a8d883c6446

import Mathlib
import Definitions.hex_f7.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RdLevOn
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_88.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRationalAtPrimesUnitaryCongruentOne
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_bf.hex_f3.Thm_GlobalTheory_Mem_Col2_adAt_inclE
import Theorems.hex_9e.hex_c1.Thm_GlobalTheory_Mem_Col2_sigR_inclE
import Theorems.hex_e2.hex_16.Thm_GlobalTheory_Mem_Col2_valued_sigR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev Matrix Formalism.L2.Forms GlobalTheory.SeeSaw.TwLev
noncomputable section
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.TwLev GlobalTheory.SeeSaw.TwLev.GlueApprox
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable [StarRing E] (hc : CMData F E)
local notation "ι" => Formalism.UG.inclE (F := F) (FiniteAdeleRing (𝓞 F) F)
local notation "σ" => Formalism.UG.sigR (CMData.sig hc) (FiniteAdeleRing (𝓞 F) F)
include hc
namespace GlobalTheory.SeeSaw.TwLev.GlueApprox
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) (m : ℕ) :
    Valued.v (algebraMap E (w.adicCompletion E) (m : E)) =
      Valued.v (algebraMap E ((conjPrime₂ w).adicCompletion E) (m : E)) := by
  have := valued_sigR hc w (ι (m : E))
  rwa [sigR_inclE, star_natCast, adAt_inclE, adAt_inclE] at this
end GlobalTheory.SeeSaw.TwLev.GlueApprox
