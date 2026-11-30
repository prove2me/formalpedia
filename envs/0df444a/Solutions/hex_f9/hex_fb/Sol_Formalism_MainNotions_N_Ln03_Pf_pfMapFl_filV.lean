-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.pfMapFl_filV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:29:34.4573+00:00
-- url     : https://prove2.me/submissions/8882d855-0803-4697-baa9-8a30aad217f8

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_05.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfMapFl
import Theorems.hex_d7.hex_d5.Thm_Formalism_MainNotions_N_Ln03_Pf_pfMapFl_map_comm
import Theorems.hex_a8.hex_a4.Thm_Formalism_ExponentWindows_E_Prim_QQ_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {Lb : LevB W} {hR : Ring9 W} {uZ : ℤ_[PD.p]ˣ} {ιZ : ℤ_[PD.p] →+* O}
variable {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (a : ℤ) (z : T₁.V ⊗[Qp] BdR) (hz : z ∈ FilV PD (LL := LL) (V := T₁.V) a) :
    pfMapFl_FdR F z ∈ FilV PD (LL := LL) (V := T₂.V) a := by
  obtain ⟨w, rfl⟩ := hz
  exact ⟨AlgebraTensorModule.map F.f LinearMap.id w,
    (pfMapFl_map_comm F.f ((PD.Fil a).restrictScalars Qp).subtype w).symm⟩
end Formalism.MainNotions.N.Ln03.Pf
