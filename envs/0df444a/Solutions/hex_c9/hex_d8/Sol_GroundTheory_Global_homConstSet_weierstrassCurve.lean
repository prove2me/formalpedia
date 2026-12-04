-- Prove2me | solution 1 for GroundTheory.Global.homConstSet_weierstrassCurve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:20:00.008325+00:00
-- url     : https://prove2.me/submissions/eeda6f74-e36d-4310-acda-673962dea126

import Mathlib
import Definitions.hex_38.hex_ba.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupAction
import Definitions.hex_a4.hex_e8.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeField
import Definitions.hex_9c.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Endomorphisms
import Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
import Theorems.hex_f5.hex_5d.Thm_GroundTheory_Global_mem_homConstSet
import Theorems.hex_ae.hex_de.Thm_GroundTheory_Global_Elliptic_homConst_latticeToHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open WeierstrassCurve GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point)
noncomputable section
open GroundTheory GroundTheory.Global
universe u
open Elliptic
namespace GroundTheory.Global
theorem _root_.solution (L₁ L₂ : PeriodPair) :
    homConstSet (weierstrassCurve L₁) (weierstrassCurve L₂) = latticeHom L₁ L₂ := by
  ext z
  rw [mem_homConstSet]
  constructor
  · rintro ⟨Q, rfl⟩
    exact homConst_mem_latticeHom Q
  · intro hz
    exact ⟨latticeToHom ⟨z, hz⟩, homConst_latticeToHom ⟨z, hz⟩⟩
end GroundTheory.Global
