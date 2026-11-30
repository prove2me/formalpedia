-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.kType_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:48:38.592435+00:00
-- url     : https://prove2.me/submissions/74983830-e58e-4539-aa31-4b5a6989605b

import Definitions.hex_7c.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PTensorGl
import Definitions.hex_1f.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PCurry
import Definitions.hex_fe.hex_31.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PJmComm
import Definitions.hex_e9.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PPiQdet
import Definitions.hex_6a.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PStepFormula
import Definitions.hex_d3.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PQdetFacts
import Definitions.hex_b0.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PWallQuot
import Definitions.hex_2f.hex_1e.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PStepChar
import Definitions.hex_12.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PSpectrum
import Definitions.hex_01.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PHeight
import Definitions.hex_02.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PChain
import Definitions.hex_e0.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PColAnti
import Definitions.hex_aa.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PTransFin
import Definitions.hex_b4.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PTransOf
import Definitions.hex_8c.hex_4e.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PTransAll
import Definitions.hex_3e.hex_b5.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PWallAlg
import Definitions.hex_dd.hex_6b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PTensorGK
import Definitions.hex_74.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PLieInv
import Definitions.hex_1d.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PSemiZero
import Definitions.hex_1a.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PSWStart
import Definitions.hex_d4.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PContract
import Definitions.hex_a8.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PYoung
import Definitions.hex_16.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PKType
import Definitions.hex_d9.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_KTypeHolds
import Theorems.hex_e5.hex_44.Thm_PositivityTheory_Rg_Cz_chain_of
import Theorems.hex_07.hex_c6.Thm_PositivityTheory_Rg_Cz_colAnti_of
import Theorems.hex_e3.hex_2e.Thm_PositivityTheory_Rg_Cz_contract_of
import Theorems.hex_e0.hex_ae.Thm_PositivityTheory_Rg_Cz_curry_holds
import Theorems.hex_b6.hex_6f.Thm_PositivityTheory_Rg_Cz_height_of
import Theorems.hex_24.hex_5a.Thm_PositivityTheory_Rg_Cz_jmComm_of
import Theorems.hex_75.hex_ad.Thm_PositivityTheory_Rg_Cz_kType_of
import Theorems.hex_c1.hex_08.Thm_PositivityTheory_Rg_Cz_lieInv_holds
import Theorems.hex_c9.hex_a8.Thm_PositivityTheory_Rg_Cz_piQdet_of
import Theorems.hex_9f.hex_70.Thm_PositivityTheory_Rg_Cz_qdetFacts_holds
import Theorems.hex_f6.hex_77.Thm_PositivityTheory_Rg_Cz_semiZero_of
import Theorems.hex_bf.hex_1c.Thm_PositivityTheory_Rg_Cz_spectrum_of
import Theorems.hex_f8.hex_17.Thm_PositivityTheory_Rg_Cz_sphAll_of
import Theorems.hex_6a.hex_b5.Thm_PositivityTheory_Rg_Cz_stepChar_of
import Theorems.hex_f7.hex_51.Thm_PositivityTheory_Rg_Cz_stepFormula_of
import Theorems.hex_70.hex_1a.Thm_PositivityTheory_Rg_Cz_swStart_holds
import Theorems.hex_f4.hex_c9.Thm_PositivityTheory_Rg_Cz_tensorGK_of
import Theorems.hex_5b.hex_da.Thm_PositivityTheory_Rg_Cz_tensorGl_holds
import Theorems.hex_27.hex_70.Thm_PositivityTheory_Rg_Cz_transAll_of
import Theorems.hex_69.hex_c8.Thm_PositivityTheory_Rg_Cz_transFin_of
import Theorems.hex_7e.hex_bb.Thm_PositivityTheory_Rg_Cz_trans_of
import Theorems.hex_9e.hex_00.Thm_PositivityTheory_Rg_Cz_wallAlg_of
import Theorems.hex_12.hex_27.Thm_PositivityTheory_Rg_Cz_wallQuot_of
import Theorems.hex_ea.hex_65.Thm_PositivityTheory_Rg_Cz_young_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
namespace PositivityTheory.Rg.Cz
theorem _root_.solution : KType := by
  have tg := tensorGl_holds
  have jm := jmComm_of tg
  have cu := curry_holds
  have qd := qdetFacts_holds
  have pq := piQdet_of tg jm
  have sf := stepFormula_of tg jm pq cu
  have sc := stepChar_of tg sf qd
  have sp := spectrum_of tg jm cu sc
  have ht := height_of tg
  have wq := wallQuot_of qd
  have ch := chain_of tg jm cu sf qd sc ht wq
  have ca := colAnti_of tg jm ht
  have tf := transFin_of tg jm sf qd sp ch ca
  have tr := trans_of tf
  have ta := transAll_of tg tr
  have tk := tensorGK_of tg
  have wa := wallAlg_of tg jm qd sp
  have li := lieInv_holds
  have co := contract_of tg qd wa tk li wq
  have sz := semiZero_of qd wa li wq
  have sa := sphAll_of swStart_holds co sz
  exact kType_of tg ta tk sa young_holds
end PositivityTheory.Rg.Cz
