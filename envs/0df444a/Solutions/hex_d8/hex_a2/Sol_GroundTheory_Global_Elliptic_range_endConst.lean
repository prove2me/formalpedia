-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.range_endConst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:07:44.169879+00:00
-- url     : https://prove2.me/submissions/58c2ffc8-b14a-4ee8-b319-913733b1ea96

import Mathlib
import Definitions.hex_97.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraic
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_50.hex_dd.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantSurjective
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Theorems.hex_b1.hex_be.Thm_GroundTheory_Global_Elliptic_endConst_vcEndEquiv
import Theorems.hex_c1.hex_71.Thm_GroundTheory_Global_Elliptic_range_endConst_weierstrassCurve

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open WeierstrassCurve WeierstrassCurve.Affine GroundTheory.Arith.Abelian
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
universe u
variable {E : WeierstrassCurve ℂ} [E.IsElliptic]
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {L : PeriodPair} {C : VariableChange ℂ} (hC : C • E = weierstrassCurve L) :
    (endConst E).range = latticeEnd L := by
  rw [← range_endConst_weierstrassCurve]
  ext z
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨vcEndEquiv C hC f, endConst_vcEndEquiv C hC f⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨f, rfl⟩ := (vcEndEquiv C hC).surjective g
    exact ⟨f, (endConst_vcEndEquiv C hC f).symm⟩
end GroundTheory.Global.Elliptic
