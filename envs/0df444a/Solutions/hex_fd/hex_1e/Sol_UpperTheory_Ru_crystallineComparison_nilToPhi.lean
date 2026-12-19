-- Prove2me | solution 1 for UpperTheory.Ru.crystallineComparison.nilToPhi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T17:20:20.399418+00:00
-- url     : https://prove2.me/submissions/790ad430-e2d3-4ff7-bd3d-ff8e38218406

import Definitions.hex_74.hex_bf.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_NilToPhiAlt
import Definitions.hex_37.hex_25.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_AdmissibleSequenceExact
import Definitions.hex_73.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PPhiKNil
import Definitions.hex_8c.hex_54.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PDvdOfNil
import Definitions.hex_29.hex_d0.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_NilToPhi
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_2c.hex_70.Thm_GlobalTheory_Pst_IsModel_isCrysAt_iff
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_e5.Thm_UpperTheory_Gal_crystallineComparison_dvdOfNil_of
import Theorems.hex_25.hex_a8.Thm_UpperTheory_Gal_crystallineComparison_nilRho_of
import Theorems.hex_6b.hex_31.Thm_UpperTheory_Gal_crystallineComparison_nilWeil_of
import Theorems.hex_80.hex_70.Thm_UpperTheory_Gal_crystallineComparison_phiKNil_of
import Theorems.hex_56.hex_a5.Thm_UpperTheory_Gal_crystallineComparison_wdModel_of
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Ru.crystallineComparison
theorem _root_.solution :
    UpperTheory.Ru.crystallineComparison.NilToPhi := by
  intro l _ P AI hT ι E Ω _ _ _ _ _ A w h O _ _ _ Bw hj a r LL r' hm hcr Q hN s u hu hQ
  refine ⟨(GlobalTheory.Pst.IsModel.isCrysAt_iff P hm).2 hcr, ?_⟩
  exact UpperTheory.Gal.crystallineComparison.phiKNil_of UpperTheory.Gal.crystallineComparison.dvdOfNil_of UpperTheory.Gal.crystallineComparison.nilWeil_of
    UpperTheory.Gal.crystallineComparison.nilRho_of UpperTheory.Gal.crystallineComparison.wdModel_of l P AI hT ι E Ω A w h O Bw hj a r LL r' hm hcr
    Q hN s u hu hQ
end UpperTheory.Ru.crystallineComparison
