-- Prove2me | solution 1 for GlobalTheory.EtaVal.val_at_partner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:51:27.539078+00:00
-- url     : https://prove2.me/submissions/322e0452-96a2-4c57-9d21-f29467943438

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArch
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_89.hex_0a.Def_Formalism_LocalToGlobal_ProjectiveLattices_PhiSetPullSub
import Definitions.hex_1d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_PhiCLeNormalizedValuationProductFormAlgebraicStatement
import Definitions.hex_fa.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_EtaProductFormValuationBound
import Theorems.hex_09.hex_bd.Thm_GlobalTheory_EtaVal_two_mul_le_of_card_div_le
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_15.hex_80.Thm_Formalism_L2_Pj_In66_phiCy_eq
import Theorems.hex_86.hex_48.Thm_Formalism_L2_Pj_resCh_prime
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_ab.hex_53.Thm_GlobalTheory_ArcPull_IsBC_injective
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_93.hex_49.Thm_GlobalTheory_T_phiC_le_normalized_valuation_product_form_algebraic
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.EtaForm GlobalTheory.EtaAn
open GlobalTheory GlobalTheory.EtaVal
namespace GlobalTheory.EtaVal
theorem _root_.solution {D : D7} {Q : Par D} (G : In66 Q) (hT : G.PinTower) (hL : G.PinLat) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : j < D.R.m) (i : ℕ) (f : Rul (Q.Xo j) Q.c) (J : Type) [Fintype J] (n : ℕ) (cf : J → ℤ)
    (xs : J → Fin n → LatMod (Q.Dw j) (5 ^ 4)) (hcard : Nat.card (LevGrp (Q.Dw j) (5 ^ 4)) = 2 * 5 ^ 4 * i)
    (hsp : Spans xs) (hrule : IsEtaRule (Q.Xo j) Q.c 5 cf xs f) (la : HeightOneSpectrum (𝓞 Q.c.F))
    (y : PtV (Q.Xo j) Q.c (algCls (Q.Xo j) Q.c) (G.PY j (WeightAlgebra.resCh la)) (G.lies j la) la) :
    ((2 * i * ((eWL Q.c.F la : ℝ) * (G.P.loc (G.dat j) (WeightAlgebra.resCh la)).phiCy (imgV y)) : ℝ) : EReal) ≤ vAtV y f := by
  obtain ⟨S, io, e, ho, y', hy, eta, hl, hq⟩ := y.2
  have hi : imgV y = eta := congrArg Prod.snd hq
  have hf : vAtV y f = nval S.V e (evI y' f) := congrFun (congrArg Prod.fst hq) f
  rw [hi, hf]
  obtain ⟨z, hr, hz⟩ := hl h2
  obtain ⟨A, bA, hb, hv⟩ := GlobalTheory.T.phiC_le_normalized_valuation_product_form_algebraic D.host.E _ (Q.Dw j) _ (Q.Xo j) Q.c la
    (G.Tw j (WeightAlgebra.resCh la)) (hT j h1 h2 _ (resCh_prime la)) S io e y' z ho hy hz
    (fun x : D.host.E => D.host.conj x) (fun a => by
      apply D.host.φ₀.injective
      rw [NumberField.IsCMField.complexEmbedding_complexConj]
      exact WeightFamilies.emb_conj D _ a)
  have hphi := In66.phiCy_eq G hL h1 h2 ⟨S, io, e, y', ho, hy, hz⟩ hr A bA hb
  have key := hv 5 (by decide) (by norm_num) J n cf xs f hsp hrule
  exact two_mul_le_of_card_div_le hcard hphi key
end GlobalTheory.EtaVal
