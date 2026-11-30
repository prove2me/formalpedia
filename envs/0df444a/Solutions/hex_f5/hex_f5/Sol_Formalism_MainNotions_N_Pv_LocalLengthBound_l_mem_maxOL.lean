-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.l_mem_maxOL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:13:29.478433+00:00
-- url     : https://prove2.me/submissions/34f18a26-c45e-46ed-b80d-05cf1b06b874

import Mathlib
import Definitions.hex_b3.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExpCritPOf
import Definitions.hex_28.hex_ba.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LemKD
import Definitions.hex_2b.hex_0a.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LMemMaxOL
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_af.hex_aa.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution {l : ℕ} [Fact l.Prime] (P : LocPrime l) (LL : FinExt l) [IsLocalRing ↥(OL LL)] :
    ((l : ℕ) : ↥(OL LL)) ∈ IsLocalRing.maximalIdeal ↥(OL LL) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨w, hw⟩
  have hv := P.v_l LL
  have h1 := (P.v_O LL (algebraMap ↥(OL LL) ↥LL.1 (w : ↥(OL LL)))).2 (w : ↥(OL LL)).2
  have h2 := (P.v_O LL (algebraMap ↥(OL LL) ↥LL.1 ((w⁻¹ : (↥(OL LL))ˣ) : ↥(OL LL)))).2
    ((w⁻¹ : (↥(OL LL))ˣ) : ↥(OL LL)).2
  have h3 : P.v LL (algebraMap ↥(OL LL) ↥LL.1 (w : ↥(OL LL))) +
      P.v LL (algebraMap ↥(OL LL) ↥LL.1 ((w⁻¹ : (↥(OL LL))ˣ) : ↥(OL LL))) = 0 := by
    rw [← AddValuation.map_mul, ← map_mul, Units.mul_inv, map_one, AddValuation.map_one]
  have h4 : P.v LL (algebraMap ↥(OL LL) ↥LL.1 (w : ↥(OL LL))) = 0 :=
    le_antisymm (le_trans (le_add_of_nonneg_right h2) h3.le) h1
  rw [hw, map_natCast] at h4
  rw [h4] at hv
  exact zero_ne_one hv
end Formalism.MainNotions.N.Pv.LocalLengthBound
