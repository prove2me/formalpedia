-- Prove2me | Theorems.hex_17.hex_a9.Thm_P2M_GlobalTheory_VB_IsSplitBy_isIso_eigen__eigen__bcaf48cd6269
-- name    : P2M_GlobalTheory_VB_IsSplitBy_isIso_eigen__eigen__bcaf48cd6269
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:36:40.39009+00:00
-- url     : https://prove2.me/theorems/17a9a535-5ee1-59ca-8fb4-dcff7653c42f
-- title:
--   P2 M Global Theory VB Is Split By is Iso eigen  eigen  bcaf48cd6269: P2 M Global Theory VB Is Split By is Iso eigen  eigen  bcaf48cd6269
-- statement:
--   The P2 M Global Theory VB Is Split By is Iso eigen  eigen  bcaf48cd6269 construction uses the P2 M Global Theory VB Is Split By is Iso eigen  eigen  bcaf48cd6269 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsQuasicoherentEigenQuot.lean#L319-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsQuasicoherentEigenQuot.lean#L319-L332

import Mathlib
import Definitions.hex_e8.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBidualNaturalityDualSheafTranspose
import Definitions.hex_33.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasicoherentEigenQuot
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self val_res homOfLinear homOfLinear_app isoOfLinear toMod fun_ext_of_cover exists_fun_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover exists_sec_of_cover germ_resM)
open GlobalTheory.QCoh (IsFiniteQC appLinear appLinear_apply stalkLinear freeModule)
open GlobalTheory GlobalTheory.VB
open scoped TensorProduct
variable {X Y : Scheme.{0}} {F G H : X.Modules} {U V W : X.Opens}
variable {O : Type} [CommRing O] {k : Type} [Field k] {ι : Type}
variable {σ : ι → (O →+* k)}
variable [Algebra k Γ(X, ⊤)] (ρ : O →+* End F)
open GlobalTheory.VB.IsSplitBy
variable [DecidableEq ι] (h : IsSplitBy σ)

theorem P2M_GlobalTheory_VB_IsSplitBy_isIso_eigen__eigen__bcaf48cd6269 (h : IsSplitBy σ) [Fintype ι] (j : ι) :
    IsIso (eigenι ρ (scal X (σ j)) ≫ eigenπ ρ (scal X (σ j))) := by sorry

alias «GlobalTheory».«VB».«IsSplitBy».«isIso_eigenι_eigenπ» := P2M_GlobalTheory_VB_IsSplitBy_isIso_eigen__eigen__bcaf48cd6269
