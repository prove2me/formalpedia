-- Prove2me | Theorems.hex_09.hex_60.Thm_GlobalTheory_Dieu_bijective_of_basis
-- name    : GlobalTheory.Dieu.bijective_of_basis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T02:38:32.33752+00:00
-- url     : https://prove2.me/theorems/0960c9f4-9755-5638-ac60-b295539c78c3
-- title:
--   Dieu: bijective of basis
-- statement:
--   The Dieu construction uses the bijective of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DieudonneFrobeniusTwistBijectiveRelFrobenius.lean#L25-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DieudonneFrobeniusTwistBijectiveRelFrobenius.lean#L25-L44

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_ae.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneFunctorBaseFunctorPropertiesStatement
import Definitions.hex_75.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneBaseChangeBasisStatement
import Definitions.hex_09.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneFrobeniusTwistBijectiveRelFrobenius
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_17.hex_84.Thm_GlobalTheory_CoordToExt_bijective_of_basis
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
open GlobalTheory GlobalTheory.Dieu

theorem GlobalTheory.Dieu.bijective_of_basis {R R' M M' : Type} [CommRing R] [CommRing R'] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R' M'] (σ : R →+* R') (hσ : Function.Bijective σ) (f : M →+ M')
    (hf : ∀ (a : R) (m : M), f (a • m) = σ a • f m) {ι : Type} [Fintype ι] (b : Module.Basis ι R M)
    (b' : Module.Basis ι R' M') (hb : ∀ i, b' i = f (b i)) : Function.Bijective f := by sorry
