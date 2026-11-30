-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.hasSum_finiteTestFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:36:49.323496+00:00
-- url     : https://prove2.me/submissions/040763b5-7106-4893-855a-30d33ac45805

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
import Theorems.hex_b1.hex_53.Thm_GroundTheory_Global_HeckeCharacter_finiteTestFun_mul_toIdele_mul_cpow
import Theorems.hex_ff.hex_54.Thm_GroundTheory_Global_HeckeCharacter_hasSum_orderTerm
import Theorems.hex_51.hex_38.Thm_GroundTheory_Global_HeckeCharacter_exists_ordFinsupp_eq
import Theorems.hex_91.hex_52.Thm_GroundTheory_Global_ordFinsupp_ofFinite_mul
import Theorems.hex_1a.hex_2f.Thm_GroundTheory_Global_ordFinsupp_ofFinite_out_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology Filter
  MeasureTheory WithZero
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun c : (FiniteAdeleRing (𝓞 K) K)ˣ ⧸ finiteIntegralUnits K ↦
      χ.finiteTestFun c.out * (χ.toIdele (ofFinite c.out) : ℂ) *
        ((finiteModule (ofFinite c.out) : ℝ) : ℂ) ^ s) (χ.LFunction s) := by
  simp_rw [χ.finiteTestFun_mul_toIdele_mul_cpow]
  have h := χ.hasSum_orderTerm hs
  rw [← ordFinsupp_ofFinite_out_injective.hasSum_iff] at h
  · exact h
  · intro n hn
    obtain ⟨b, hb⟩ := exists_ordFinsupp_eq n
    obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul (finiteIntegralUnits K) b
    refine absurd ⟨(b : (FiniteAdeleRing (𝓞 K) K)ˣ ⧸ finiteIntegralUnits K), ?_⟩ hn
    change ordFinsupp K (ofFinite (QuotientGroup.mk (s := finiteIntegralUnits K) b).out) = n
    rw [hw, ordFinsupp_ofFinite_mul b w.2, hb]
end GroundTheory.Global.HeckeCharacter
