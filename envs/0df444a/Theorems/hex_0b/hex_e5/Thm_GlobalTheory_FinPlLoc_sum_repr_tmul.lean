-- Prove2me | Theorems.hex_0b.hex_e5.Thm_GlobalTheory_FinPlLoc_sum_repr_tmul
-- name    : GlobalTheory.FinPlLoc.sum_repr_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:34:38.032878+00:00
-- url     : https://prove2.me/theorems/0be5b6c9-5261-542b-a189-3d5f4f7d69b1
-- title:
--   Fin Pl Loc: sum repr tmul
-- statement:
--   The Fin Pl Loc construction uses the sum repr tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntCoordsEv.lean#L72-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntCoordsEv.lean#L72-L77

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_2a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticesAgreeAlmostEverywhere
import Definitions.hex_09.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticesConjugateAtFinitePlaceStatement
import Definitions.hex_5e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntCoordsEv
import Theorems.hex_16.hex_91.Thm_Formalism_FourierDecayAlt_P_HenselRootsBounded_basis
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cb.hex_f5.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel IsLocalRing GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
open GlobalTheory GlobalTheory.FinPlLoc
open NumberField
variable {D : D7}

theorem GlobalTheory.FinPlLoc.sum_repr_tmul (w : Pl D) (y : Fv D.host.F w ⊗[D.host.F] D.host.E) :
    ∑ i, (Algebra.TensorProduct.basis (Fv D.host.F w) (Module.finBasis D.host.F D.host.E)).repr y i ⊗ₜ[D.host.F]
      (Module.finBasis D.host.F D.host.E) i = y := by sorry
