-- Prove2me | solution 2 for GroundTheory.Brauer.H2mul.coe_toRelBrauer
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:31.940485+00:00
-- url     : https://prove2.me/submissions/cc039b94-8748-4f5f-a0e9-a31e97c0bb43

import Mathlib
import Definitions.hex_e2.hex_ee.Def_GroundTheory_Brauer_CrossedProduct
import Definitions.hex_cb.hex_d7.Def_GroundTheory_Brauer_CrossedProductSimple
import Definitions.hex_af.hex_65.Def_GroundTheory_Brauer_CrossedProductMaps
import Definitions.hex_b9.hex_af.Def_GroundTheory_Brauer_CrossedProductRegular
import Definitions.hex_06.hex_6c.Def_GroundTheory_Brauer_CrossedProductInj
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_de.hex_54.Def_GroundTheory_Brauer_IsBrauerEquivalentIffNonemptyAlgEquiv
import Definitions.hex_cf.hex_f2.Def_GroundTheory_Brauer_BaseChangeCSA
import Definitions.hex_be.hex_52.Def_GroundTheory_Brauer_BaseChange
import Definitions.hex_cd.hex_32.Def_GroundTheory_Brauer_MulDistribMulActionQuotientFixedPoints
import Definitions.hex_86.hex_e8.Def_GroundTheory_Brauer_CrossedProductTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Brauer
open groupCohomology TensorProduct
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
open GroundTheory.Brauer.H2mul
theorem solution (x : H2mul (L ≃ₐ[K] L) Lˣ) :
    (toRelBrauer K L x : BrauerGroup.{u, u} K) = toBrauer K L x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold BrauerGroup; try unfold toBrauer; first | rfl | simp_all | ring | omega | grind | aesop)
