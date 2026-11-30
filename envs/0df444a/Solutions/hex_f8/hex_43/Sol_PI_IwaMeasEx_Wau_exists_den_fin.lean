-- Prove2me | solution 1 for PI.IwaMeasEx.Wau.exists_den_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:21:05.607907+00:00
-- url     : https://prove2.me/submissions/00fc07ab-1d3d-42f7-a23d-96f896048f0f

import Definitions.hex_84.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwaStmt
import Definitions.hex_d4.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdeleRing
import Theorems.hex_26.hex_fc.Thm_PI_IwaMeasEx_Wau_exists_den
import Theorems.hex_be.hex_1c.Thm_PI_IwaMeasEx_Wau_intF_of_int
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Wau
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F]
namespace PI.IwaMeasEx.Wau
theorem _root_.solution {κ : Type} [Fintype κ] (f : κ → F) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, IntF ((m : F) * f i) := by
  classical
  choose m hm a ha using fun i => exists_den (f i)
  refine ⟨∏ i, m i, Finset.prod_pos fun i _ => hm i, fun i => ?_⟩
  obtain ⟨q, hq⟩ : m i ∣ ∏ j, m j := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  have : ((∏ j, m j : ℕ) : F) * f i = algebraMap (𝓞 F) F ((q : 𝓞 F) * a i) := by
    rw [hq, map_mul, ← ha i]; push_cast; ring
  rw [this]; exact intF_of_int _
end PI.IwaMeasEx.Wau
