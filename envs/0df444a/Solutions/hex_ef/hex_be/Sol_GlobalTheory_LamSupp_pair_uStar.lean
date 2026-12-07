-- Prove2me | solution 1 for GlobalTheory.LamSupp.pair_uStar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:28:51.030242+00:00
-- url     : https://prove2.me/submissions/34b6755d-9780-4a05-a544-92fee620a570

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UAtMemIsoB
import Definitions.hex_a7.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLocallyConstant
import Definitions.hex_97.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCoefficientTendstoZero
import Definitions.hex_46.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCoefficientIdeleScaling
import Definitions.hex_ea.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCharacterAnnihilatorCompact
import Definitions.hex_3c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalUnitLevi
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_01.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeALocalPartHypothesisStatement
import Definitions.hex_1a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriplePairLocalPartCaseA
import Theorems.hex_2c.hex_fb.Thm_GlobalTheory_LamSupp_hTens_uStar
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_be.hex_78.Thm_GlobalTheory_AdelicU_cm_conj_conj
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_bd.hex_15.Thm_GlobalTheory_LocPair_compFin_liftT
import Theorems.hex_e6.hex_8a.Thm_GlobalTheory_LocPair_evFin_trace
import Theorems.hex_49.hex_fd.Thm_GlobalTheory_LocPair_form_swap_skew
import Theorems.hex_32.hex_3f.Thm_GlobalTheory_LocPair_locCo_pair
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.LamSupp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n n₁ d d₁ : ℕ}
open GlobalTheory.ConeSoB
namespace GlobalTheory.LamSupp
theorem _root_.solution {σ : E →ₐ[F] E} (B : Base F E) {b a' : ℕ} (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')) (hC : CfgA B G G₁ H H') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (hT : IsTriple B G X om om') (v : Pl F) (x t : Fv F v ⊗[F] E) :
    (GlobalTheory.LatVac.locCo G.M.co v (GlobalTheory.VanishLoc.uAt H H' v x)).1 ⬝ᵥ
                 (GlobalTheory.LatVac.locCo G.M.co v (uStar σ H H' (GlobalTheory.VanishLoc.liftT v t))).2 -
      (GlobalTheory.LatVac.locCo G.M.co v (uStar σ H H' (GlobalTheory.VanishLoc.liftT v t))).1 ⬝ᵥ
        (GlobalTheory.LatVac.locCo G.M.co v (GlobalTheory.VanishLoc.uAt H H' v x)).2 =
      Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (x * t) := by
  haveI : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hT.base.cm.2.2.1]; norm_num)
  have hσ := cm_conj_conj hT.base.cm
  have hxy : form σ G.V.J H.x H.y = 1 := hC.hH.xy
  have hyx : form σ G.W.J H'.y H'.x = -1 := by
    rw [GlobalTheory.LocPair.form_swap_skew hσ _ hT.geo.hW.skew, hC.hH'.xy, map_one]
  rw [GlobalTheory.LocPair.locCo_pair, GlobalTheory.WeilM.symp, hTens_uStar hσ, GlobalTheory.LocPair.evFin_trace, hxy, hyx, map_one, map_neg,
    map_one]
  have e : (-1 : AE F E) * (GlobalTheory.VanishLoc.liftT v x * GlobalTheory.VanishLoc.liftT v t * 1 * -1) =
      GlobalTheory.VanishLoc.liftT v x * GlobalTheory.VanishLoc.liftT v t := by ring
  rw [e, map_mul, GlobalTheory.LocPair.compFin_liftT, GlobalTheory.LocPair.compFin_liftT]
end GlobalTheory.LamSupp
