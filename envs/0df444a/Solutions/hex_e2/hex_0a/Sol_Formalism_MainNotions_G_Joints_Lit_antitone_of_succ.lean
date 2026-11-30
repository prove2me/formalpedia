-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.Lit.antitone_of_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T10:21:45.105848+00:00
-- url     : https://prove2.me/submissions/7259afeb-55b0-4e41-9ebf-0f3254723c23

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_01.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IndexOffRange
import Definitions.hex_b1.hex_ce.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_FinalP
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.Lit
namespace Formalism.MainNotions.G.Joints.Lit
theorem _root_.solution {n : ℕ} (μ : Fin n → ℤ) (h : ∀ (a : Fin n) (ha : a.1 + 1 < n), μ ⟨a.1 + 1, ha⟩ ≤ μ a) :
    Antitone μ := by
  intro a b hab
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  have hab' : a ≤ b := hab
  clear hab
  revert hb
  induction b, hab' using Nat.le_induction with
  | base => intro hb; exact le_rfl
  | succ k hak ih =>
    intro hb
    exact (h ⟨k, by omega⟩ hb).trans (ih (by omega))
end Formalism.MainNotions.G.Joints.Lit
