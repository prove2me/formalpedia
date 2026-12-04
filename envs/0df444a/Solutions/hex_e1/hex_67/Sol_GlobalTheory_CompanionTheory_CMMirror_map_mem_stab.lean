-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CMMirror.map_mem_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:02:40.63796+00:00
-- url     : https://prove2.me/submissions/288d8b36-48ca-455e-93a0-d5846fd71afb

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolic
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CMMirror
open Matrix PositivityTheory.RgEis
open scoped NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {R R' : Type} [CommRing R] [CommRing R'] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.CMMirror
theorem _root_.solution (e : R ≃+* R') (g : GL ι R) (s : Set ι) :
    Matrix.GeneralLinearGroup.map e.toRingHom g ∈ stab R' s ↔ g ∈ stab R s := by
  have key : ∀ (x : GL ι R) (r c : ι),
      ((Matrix.GeneralLinearGroup.map e.toRingHom x : GL ι R') : Matrix ι ι R') r c = 0 ↔ (x : Matrix ι ι R) r c = 0 := by
    intro x r c
    rw [Matrix.GeneralLinearGroup.map_apply]
    exact map_eq_zero_iff e e.injective
  constructor
  · intro h r hr c hc
    have := h r hr c hc
    rw [← map_inv] at this
    exact ⟨(key _ _ _).1 this.1, (key _ _ _).1 this.2⟩
  · intro h r hr c hc
    rw [← map_inv]
    exact ⟨(key _ _ _).2 (h r hr c hc).1, (key _ _ _).2 (h r hr c hc).2⟩
end GlobalTheory.CompanionTheory.CMMirror
