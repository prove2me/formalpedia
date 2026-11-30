-- Prove2me | Theorems.hex_1e.hex_28.Thm_P2M_GroundTheory_Brauer_CrossedProduct_isMulCocycle__mul_59f558ca0817
-- name    : P2M_GroundTheory_Brauer_CrossedProduct_isMulCocycle__mul_59f558ca0817
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T13:07:57.777915+00:00
-- url     : https://prove2.me/theorems/1e28206d-e45b-5597-84b1-5da8fa76af97
-- title:
--   P2 M Ground Theory Brauer Crossed Product is Mul Cocycle  mul 59f558ca0817: P2 M Ground Theory Brauer Crossed Product is Mul Cocycle  mul 59f558ca0817
-- statement:
--   The P2 M Ground Theory Brauer Crossed Product is Mul Cocycle  mul 59f558ca0817 construction uses the P2 M Ground Theory Brauer Crossed Product is Mul Cocycle  mul 59f558ca0817 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/Brauer/CrossedProductTensor.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/Brauer/CrossedProductTensor.lean#L36-L37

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
open GroundTheory.Brauer.CrossedProduct
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [DecidableEq (L ≃ₐ[K] L)]
variable {f g : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) → Lˣ}
omit [FiniteDimensional K L] [DecidableEq (L ≃ₐ[K] L)]

theorem P2M_GroundTheory_Brauer_CrossedProduct_isMulCocycle__mul_59f558ca0817 (hf : IsMulCocycle₂ f) (hg : IsMulCocycle₂ g) : IsMulCocycle₂ (f * g) := by sorry

alias «GroundTheory».«Brauer».«CrossedProduct».«isMulCocycle₂_mul» := P2M_GroundTheory_Brauer_CrossedProduct_isMulCocycle__mul_59f558ca0817
