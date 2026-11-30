-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.hstr_Q_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:59:55.241205+00:00
-- url     : https://prove2.me/submissions/d79ba429-1db3-4e04-9b03-f24e058ff11f

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_63.hex_87.Thm_Formalism_MainNotions_LiftingTheory_lreg_Q
import Theorems.hex_8a.hex_4d.Thm_Formalism_MainNotions_LiftingTheory_hstr_p_mem
import Theorems.hex_7a.hex_98.Thm_P2M_Formalism_MainNotions_LiftingTheory_hstr___mem_f06a77abc5c9
import Theorems.hex_55.hex_0a.Thm_P2M_Formalism_MainNotions_LiftingTheory_hstr__pow_mem_6c5561001b0a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) : W.Q ∈ hstrI O n PD.p := by
  obtain ⟨r, hr⟩ := lreg_Q W
  rw [hr]
  exact Ideal.add_mem _ hstr_p_mem (Ideal.mul_mem_right _ _ (hstr_φpow_mem W _ _ hstr_π_mem))
end Formalism.MainNotions.LiftingTheory
