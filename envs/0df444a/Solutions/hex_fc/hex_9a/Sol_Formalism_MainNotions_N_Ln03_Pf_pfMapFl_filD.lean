-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.pfMapFl_filD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:43:22.933784+00:00
-- url     : https://prove2.me/submissions/ad9c79c1-9f83-44b0-8381-970197b0dde7

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_05.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfMapFl
import Theorems.hex_08.hex_cd.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_pfMapFl__V_0028281c5b38
import Theorems.hex_1f.hex_0d.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_pfMapFl__pow_8fa77c2e451e
import Theorems.hex_9b.hex_c4.Thm_Formalism_MainNotions_N_Ln03_Pf_pfMapFl_dcrisL
import Theorems.hex_3d.hex_87.Thm_Formalism_MainNotions_N_Ln03_Pf_pfMapFl_filCris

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
theorem _root_.solution {c : ZMod n} (h : MemD W F c) (s : ℕ) (u : ℤ) (x : Dc W T₁ c)
    (hx : x ∈ FilD W T₁ c s u) : dmapOf h x ∈ FilD W T₂ c s u := by
  have hx' : ιV PD (LL := LL) (V := T₁.V) (x : T₁.V ⊗[Qp] B) ∈ FilLev W T₁ c s u := hx
  obtain ⟨y', hy', hxy⟩ := Submodule.mem_map.1 hx'
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hy'
  show ιV PD (LL := LL) (V := T₂.V) (pfMapFl_Fb F (x : T₁.V ⊗[Qp] B)) ∈ FilLev W T₂ c s u
  refine Submodule.mem_map.2 ⟨_, Submodule.mem_map.2 ⟨pfMapFl_Fb F y,
    ⟨pfMapFl_filCris F u y hy.1, pfMapFl_dcrisL F _ y hy.2⟩, rfl⟩, ?_⟩
  rw [pfMapFl_φpow, pfMapFl_ιV, pfMapFl_ιV, hxy]
end Formalism.MainNotions.N.Ln03.Pf
