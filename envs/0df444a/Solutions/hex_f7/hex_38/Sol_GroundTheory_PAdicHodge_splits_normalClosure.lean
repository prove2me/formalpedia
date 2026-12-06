-- Prove2me | solution 1 for GroundTheory.PAdicHodge.splits_normalClosure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:55:14.169363+00:00
-- url     : https://prove2.me/submissions/044ccd09-58f2-4252-a87a-99deebcceef9

import Mathlib
import Definitions.hex_55.hex_a1.Def_GroundTheory_PAdicHodge_BCrisTensorKAlg
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_6b.hex_91.Def_GroundTheory_PAdicHodge_BCrisTensorK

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
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
namespace GroundTheory.PAdicHodge
theorem _root_.solution (x : K) :
    ((minpoly (maxUnramified p K) x).map
      (algebraMap (maxUnramified p K) (IntermediateField.normalClosure (maxUnramified p K) K (PadicAlgCl p)))).Splits := by
  have hxN : algebraMap K (PadicAlgCl p) x ∈ IntermediateField.normalClosure (maxUnramified p K) K (PadicAlgCl p) :=
    (IsScalarTower.toAlgHom (maxUnramified p K) K (PadicAlgCl p)).fieldRange_le_normalClosure
      ⟨x, rfl⟩
  have h := Normal.splits (inferInstance : Normal (maxUnramified p K)
    (IntermediateField.normalClosure (maxUnramified p K) K (PadicAlgCl p))) ⟨_, hxN⟩
  rwa [IntermediateField.minpoly_eq, minpoly.algebraMap_eq (algebraMap K (PadicAlgCl p)).injective] at h
end GroundTheory.PAdicHodge
