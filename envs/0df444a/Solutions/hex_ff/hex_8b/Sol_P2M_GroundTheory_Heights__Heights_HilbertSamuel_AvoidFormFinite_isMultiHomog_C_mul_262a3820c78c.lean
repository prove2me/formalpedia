-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_isMultiHomog_C_mul_262a3820c78c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:21:14.160051+00:00
-- url     : https://prove2.me/submissions/6f785e20-1040-4bd6-8634-2a92f9b7da4d

import Mathlib
import Definitions.hex_60.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAvoidFormFinite
import Definitions.hex_aa.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreRepresentatives
import Definitions.hex_ce.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAvoidFormFinite
import Theorems.hex_8d.hex_29.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_isMultiHomog_iff_836beb0c24e5
import Theorems.hex_1c.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiHomog_iff_c75df70a60fa


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
theorem _root_.solution {f : MRingOver ℂ ι} {a : K → ℕ} (hf : IsMultiHomog f a) (c : ℂ) :
    IsMultiHomog (C c * f) a := by
  rw [isMultiHomog_iff] at hf ⊢
  intro m hm
  rw [coeff_C_mul] at hm
  exact hf m (right_ne_zero_of_mul hm)
end GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
