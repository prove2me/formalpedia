-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Rep.ValExists.span_ev_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:31:07.3435+00:00
-- url     : https://prove2.me/submissions/12d31ffe-be6b-4203-95cf-0374e50d8325

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_0b.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValFam
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_ed.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundleStatement
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_b7.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_VectorsAtComplexPoint
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_87.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRank
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelEigenvectorsActionStatement
import Definitions.hex_d0.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentPointCmEigenFrame
import Theorems.hex_34.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_ValExists_mem_span_of_val
import Theorems.hex_7f.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_ValExists_ev_mem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory.CompanionTheory.Ar.Flat.Rep
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Rep GlobalTheory.CompanionTheory.Ar.Flat.Rep.ValExists
variable {Ω F V ER : Type} [Field Ω] [Field F] [AddCommGroup V] [Module Ω V] [AddCommGroup ER] [Module F ER]
  {A : Subring Ω} {L : Submodule A V}
namespace GlobalTheory.CompanionTheory.Ar.Flat.Rep.ValExists
theorem _root_.solution (ev : L →+ ER) (hev : ∀ a : A, ∃ r : F, ∀ e : L, ev (a • e) = r • ev e) (Q Q' : Set L)
    (h : Submodule.span A (Subtype.val '' Q) ≤ Submodule.span A (Subtype.val '' Q')) :
    Submodule.span F (ev '' Q) ≤ Submodule.span F (ev '' Q') := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨e, he, rfl⟩
  exact ev_mem_span ev hev Q' e (mem_span_of_val Q' e (h (Submodule.subset_span ⟨e, he, rfl⟩)))
end GlobalTheory.CompanionTheory.Ar.Flat.Rep.ValExists
