-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.cmap_X_pderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:21:02.830493+00:00
-- url     : https://prove2.me/submissions/ea685382-d601-45fe-a29e-820d22402a02

import Definitions.hex_97.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDecompProved
import Definitions.hex_4c.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH2BaseChange
import Definitions.hex_85.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CmapMemRestrictSupport
import Theorems.hex_a7.hex_0a.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_cmap_monomial
import Theorems.hex_8a.hex_be.Thm_P2M_Formalism_MainNotions_G_SymmetricFormBlocks_X_mul_monomial__e66f428a65ec
import Theorems.hex_41.hex_2a.Thm_Formalism_GM_GammaExpansion_IsPD_add
import Theorems.hex_b5.hex_1f.Thm_Formalism_GM_GammaExpansion_IsPD_congr
import Theorems.hex_d1.hex_a5.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_add
import Theorems.hex_8b.hex_b2.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_congr
import Theorems.hex_84.hex_2e.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_add
import Theorems.hex_e8.hex_f5.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_congr
import Theorems.hex_da.hex_ae.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_add
import Theorems.hex_1f.hex_e6.Thm_P2M_Formalism_GM_FrozenVariableComponents_X_mul_monomial__a165fb611689


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G
variable {K L σ : Type} [CommRing K] [CommRing L] (f : K →+ L)
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (v w : σ) (y : MvPolynomial σ K) :
    cmap f (X v * pderiv w y) = X v * pderiv w (cmap f y) := by
  classical
  induction y using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [pderiv_monomial, cmap_monomial, pderiv_monomial, X_mul_monomial', X_mul_monomial', cmap_monomial]
    congr 1
    rw [mul_comm c, mul_comm (f c)]
    have e1 : ((n w : ℕ) : K) * c = (n w) • c := (nsmul_eq_mul _ _).symm
    have e2 : ((n w : ℕ) : L) * f c = (n w) • f c := (nsmul_eq_mul _ _).symm
    rw [e1, e2, map_nsmul]
  | add p q hp hq =>
    rw [map_add, mul_add, cmap_add, hp, hq, cmap_add, map_add, mul_add]
end Formalism.MainNotions.G.SymmetricFormBlocks
