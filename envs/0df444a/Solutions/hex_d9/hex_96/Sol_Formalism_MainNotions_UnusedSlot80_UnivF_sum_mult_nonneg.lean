-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UnivF.sum_mult_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:40:33.530795+00:00
-- url     : https://prove2.me/submissions/920ad9cb-d0fd-42c0-a4c6-10e3b87facdf

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Theorems.hex_7c.hex_e4.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_fildR_anti
import Theorems.hex_14.hex_e8.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_sum_mult

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Submodule
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module TensorProduct Submodule
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
namespace Formalism.MainNotions.UnusedSlot80.UnivF
theorem _root_.solution (τ : K →ₐ[Qp] LL) [FiniteDimensional LL ↥(DdRE PD ρ τ)] (η : ℕ) :
    0 ≤ ∑ a ∈ Finset.Icc (-(η : ℤ)) η, multV PD ρ τ a := by
  rw [sum_mult PD ρ τ η]
  have hle : FildR PD ρ τ ((η : ℤ) + 1) ≤ FildR PD ρ τ (-(η : ℤ)) := fildR_anti PD ρ (by omega)
  have : FiniteDimensional LL ↥(FildR PD ρ τ (-(η : ℤ))) :=
    Submodule.finiteDimensional_of_le (inf_le_left : FildR PD ρ τ (-(η : ℤ)) ≤ DdRE PD ρ τ)
  have := Submodule.finrank_mono hle
  omega
end Formalism.MainNotions.UnusedSlot80.UnivF
