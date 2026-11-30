-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocTop.isOpen_unitGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:39:18.17109+00:00
-- url     : https://prove2.me/submissions/2b42aab3-2706-4b6c-b3df-1b82e1d4d2f1

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_44.hex_95.Def_GroundTheory_LocalFields_Uniqueness
import Definitions.hex_db.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapTorusSurjective
import Theorems.hex_4c.hex_3e.Thm_GlobalTheory_CompanionTheory_LocTop_isOpen_intMat
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_CompanionTheory_LocTop_unitGL_eq_preimage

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
theorem _root_.solution : IsOpen (unitGL (n := Fin n) F : Set (GL (Fin n) F)) := by
  rw [unitGL_eq_preimage]
  exact ((isOpen_intMat F n).prod ((isOpen_intMat F n).preimage MulOpposite.continuous_unop)).preimage
    Units.continuous_embedProduct
end GlobalTheory.CompanionTheory.LocTop
