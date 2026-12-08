-- Prove2me | solution 1 for GlobalTheory.Core.Rk.ThetaOf.integral_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T06:38:56.740685+00:00
-- url     : https://prove2.me/submissions/36420361-edc7-419d-a5ff-766533f368e8

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSummableBoundSchwartzMajorantRationalTransStatement
import Definitions.hex_58.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatAdelicMatrixContinuousLeMajorantStatement
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_5c.hex_85.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SchwartzBruhatMixedFamilies
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_24.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HeckeFormNSOfHeckeForm
import Definitions.hex_04.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaSeriesSchwartzBruhatContinuousSchrodinger
import Theorems.hex_08.hex_8e.Thm_GlobalTheory_Core_Rk_ThetaOf_exists_symplO_eq
import Theorems.hex_41.hex_39.Thm_GlobalTheory_Core_Rk_ThetaOf_integral_char_eq_zero
import Theorems.hex_a5.hex_e2.Thm_GlobalTheory_Core_Rk_ThetaOf_symplO_add_right
import Theorems.hex_fe.hex_58.Thm_GlobalTheory_MixModel_ratMx_mul
import Theorems.hex_43.hex_b5.Thm_GlobalTheory_MixModel_rat_mem
import Theorems.hex_f0.hex_4d.Thm_GlobalTheory_PlaceModel_symplO_add_right
import Theorems.hex_10.hex_3b.Thm_GlobalTheory_RatAnnih_exists_symplO_eq
import Theorems.hex_98.hex_a0.Thm_GlobalTheory_RatAnnih_ratL_annihilator
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal ENNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP GlobalTheory.Core.Rk.SWLaw
open GlobalTheory.Core.Rk.SW
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.ThetaOf
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ}
variable {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.Core.Rk.ThetaOf
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (d : HypDec S S₀ ρ) (T : HSp D) {μ : Measure (Mx D T.rank ρ)}
    {𝓕 : Set (Mx D T.rank ρ)} (h : IsCovolOne (ratMx D T.rank ρ) μ 𝓕) {ξ : Matrix (Fin T.rank) (Fin ρ) D.host.E}
    (hξ : ξ ≠ 0) : ∫ a in 𝓕, ψ (symplO S T (d.extX T (rat ξ)) (d.extY T a)) ∂μ = 0 := by
  obtain ⟨t, ht⟩ := hψ.1.2.2.2
  obtain ⟨u, hu⟩ := exists_symplO_eq d T hξ t
  refine integral_char_eq_zero h _ (fun a b => ?_) (fun γ hγ => ?_) (u := u) (by rw [hu]; exact ht)
  · rw [map_add, symplO_add_right, AddChar.map_add_eq_mul]
  · exact (GlobalTheory.RatAnnih.ratL_annihilator D ψ hψ S T _).2 (ratMx_mul (rat_mem _) (rat_mem _)) _
      (ratMx_mul hγ (rat_mem _))
end GlobalTheory.Core.Rk.ThetaOf
