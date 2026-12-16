-- Prove2me | solution 1 for GlobalTheory.LatAway.latAd_fg_of_latCo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:42:21.182666+00:00
-- url     : https://prove2.me/submissions/bd0f0ee7-6545-43f5-95d1-2b0bab5e2e17

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_70.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeLocalizationCompanionLatticeEqOfLocalizatioStatement
import Definitions.hex_e8.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicMatrixOneAtPlaceScaledPreservesCompletedLaStatement
import Definitions.hex_33.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizedLatticeEqOfAdelicMatricesAgreeAtPlace
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_cb.hex_f0.Thm_Formalism_MainNotions_G_KAat_toLE_apply
import Theorems.hex_37.hex_af.Thm_GlobalTheory_TwU_mvL_mul
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open Formalism.UG (bc prV)
open Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.LatAway
namespace GlobalTheory.LatAway
theorem _root_.solution {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
    (sp : Spaces R F E) {N : ℕ} (J : Matrix (Fin N) (Fin N) E) (co : GL (Fin N) E) (a : 𝓞 E)
    (y : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (Lb : Submodule (𝓞 E) (Fin N → E))
    (h : (latCo sp J co a y Lb).FG) : (latAd y Lb).FG := by
  have h1 : (mvL co⁻¹ (latCo sp J co a y Lb)).FG := h.map _
  haveI := isNoetherian_of_fg_of_noetherian _ h1
  refine Submodule.FG.of_le_of_isNoetherian (T := mvL co⁻¹ (latCo sp J co a y Lb)) ?_
  unfold latCo
  rw [← mvL_mul, inv_mul_cancel]
  have h2 : mvL (1 : GL (Fin N) E) (compan (sp := sp) J a (latAd y Lb)) = compan (sp := sp) J a (latAd y Lb) := by
    unfold mvL
    convert Submodule.map_id _
    refine LinearMap.ext fun z => ?_
    show toLE 1 z = z
    rw [toLE_apply, Units.val_one, Matrix.one_mulVec]
  rw [h2]
  exact le_sup_left
end GlobalTheory.LatAway
