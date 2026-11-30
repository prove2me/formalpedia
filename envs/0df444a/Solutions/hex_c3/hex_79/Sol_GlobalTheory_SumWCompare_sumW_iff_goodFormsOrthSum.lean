-- Prove2me | solution 1 for GlobalTheory.SumWCompare.sumW_iff_goodFormsOrthSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:18:35.917178+00:00
-- url     : https://prove2.me/submissions/d4320e15-5018-4cb4-a3b2-d34dffe647e9

import Mathlib
import Definitions.hex_72.hex_6a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GoodIdempotentBadPlaces
import Definitions.hex_a0.hex_0d.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GoodReductionModelReading
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_37.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWIffGoodFormsOrthSum
import Theorems.hex_75.hex_f8.Thm_GlobalTheory_SumWCompare_exists_placeMatch
import Theorems.hex_53.hex_7d.Thm_GlobalTheory_SumWCompare_isBadSet_iff
import Theorems.hex_f8.hex_61.Thm_GlobalTheory_SumWCompare_conclusion_iff
import Theorems.hex_9c.hex_a7.Thm_Formalism_L2_DIV_mem_primesOf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR Formalism.IndefR.Mult
open Formalism.L2.DIV (Pl kP primesOf IsTypeDatum G0 IsGenericPsi mem_primesOf)
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.SumWCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters.factPrime
variable {D : D7}
namespace GlobalTheory.SumWCompare
theorem _root_.solution (D : D7) : GoodReductionModelReading.SumW D ↔ GoodIdempotentBadPlaces.GoodFormsOrthSum D := by
  constructor
  · intro H θ hθ pb h om hom ψ hψ βm hβm Mm j h1 h2 β hβ M
    obtain ⟨pl, hpl, ⟨red⟩⟩ := exists_placeMatch h
    have hm := D.sp.W_rank D.R.m (h1.trans h2) le_rfl
    have hj := D.sp.W_rank j h1 h2
    exact (conclusion_iff θ h pl red om ψ hm Mm βm j hj M β).1
      (H θ hθ pb _ ⟨h, rfl⟩ pl hpl red ψ hψ om hom _ ((isBadSet_iff _).2 rfl) hm Mm βm hβm j h1 h2 hj M β hβ)
  · rintro H θ hθ pb Pg ⟨h, rfl⟩ pl - red ψ hψ om hom Sb hSb hm Mm βm hβm j h1 h2 hj M β hβ
    obtain rfl := (isBadSet_iff Sb).1 hSb
    exact (conclusion_iff θ h pl red om ψ hm Mm βm j hj M β).2 (H θ hθ pb h om hom ψ hψ βm hβm Mm j h1 h2 β hβ M)
end GlobalTheory.SumWCompare
