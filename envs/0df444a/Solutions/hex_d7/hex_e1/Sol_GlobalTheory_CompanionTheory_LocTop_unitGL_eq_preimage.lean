-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocTop.unitGL_eq_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:29:36.53366+00:00
-- url     : https://prove2.me/submissions/4d5c4afc-086b-46b8-9037-cdf4e19acb03

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_44.hex_95.Def_GroundTheory_LocalFields_Uniqueness
import Definitions.hex_db.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapTorusSurjective
import Theorems.hex_e7.hex_32.Thm_GlobalTheory_CompanionTheory_LocTop_mem_unitGL_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Loc GroundTheory.LocalField Topology
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocTop
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable (n : ℕ)
variable [T2Space F]
namespace GlobalTheory.CompanionTheory.LocTop
theorem _root_.solution :
    (unitGL (n := Fin n) F : Set (GL (Fin n) F)) =
      Units.embedProduct (Matrix (Fin n) (Fin n) F) ⁻¹'
        (intMat F n ×ˢ (MulOpposite.unop ⁻¹' intMat F n)) := by
  ext g
  exact mem_unitGL_iff F n g
end GlobalTheory.CompanionTheory.LocTop
