-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.ParM.un
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:04:40.234573+00:00
-- url     : https://prove2.me/submissions/c205dfdb-4299-4945-867b-7ee6d62552ce

import Definitions.hex_c7.hex_1b.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocBox
import Definitions.hex_bb.hex_35.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocCount
import Definitions.hex_03.hex_df.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_ExtendedCharacterUnit
import Definitions.hex_92.hex_ca.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocSets
import Theorems.hex_e5.hex_1d.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_intM_iff
import Theorems.hex_c8.hex_6e.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_SmM_int
import Theorems.hex_6b.hex_08.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_det_blocks
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val MeasureTheory
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl instMeasMat)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
namespace CompanionTheory.D.Upq.DoubleCosetLemmas
namespace ParM
theorem _root_.solution {r c : ℕ} {x : Matrix (Fin (r + c)) (Fin (r + c)) (Cv v)} (h : ParM x) : UnM x := by
  have hx : IntM x := (intM_iff x).2 ⟨h.1.1, h.2.1.int, h.2.2.1, h.2.2.2.1⟩
  refine ⟨hx, ?_⟩
  have h1 := det_blocks hx h.2.1
  have h2 : Valued.v ((bAA x).det * (bDD x).det) = 1 := by rw [map_mul, h.1.2, h.2.2.2.2, one_mul]
  rw [← sub_add_cancel x.det ((bAA x).det * (bDD x).det),
    Valuation.map_add_eq_of_lt_right _ (by rwa [h2]), h2]
end ParM
end CompanionTheory.D.Upq.DoubleCosetLemmas
