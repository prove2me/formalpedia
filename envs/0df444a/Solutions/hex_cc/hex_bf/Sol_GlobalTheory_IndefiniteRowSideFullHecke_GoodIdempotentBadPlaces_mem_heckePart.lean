-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.GoodIdempotentBadPlaces.mem_heckePart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:07:15.715052+00:00
-- url     : https://prove2.me/submissions/f57187fa-5a4d-40a5-a547-f1f9cedb905f

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LevelCuspCharacters
import Definitions.hex_72.hex_6a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GoodIdempotentBadPlaces
import Theorems.hex_52.hex_72.Thm_Formalism_IndefR_Mult_mem_partFull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR.Lev Formalism.IndefR.Mult
open Formalism.L2.DIV (Pl kP primesOf IsTypeDatum G0 LevDat P0 IsGenericPsi)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters (SSParam GoodAt typeChar centralIdem chiTame IsGeneratorFamily)
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GoodIdempotentBadPlaces
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters.factPrime
variable {D : D7}
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
  {pb : Fin 2 → 𝓞 D.host.E} (h : IsTypeDatum D.host.g pb) (om : ∀ i : Fin 2, (ZMod (D.host.g i))ˣ →* ℂˣ)
  (ψ : ∀ w : Pl D.host.E, AddChar (kP w) ℂ)
  (j : ℕ) (β : GL (Fin (D.sp.W j).rank) (EAf D)) (M : Model D j)
namespace GlobalTheory.IndefiniteRowSideFullHecke.GoodIdempotentBadPlaces
theorem _root_.solution (c : EigSys D) (T : MMap M) :
    T ∈ heckePart θ h om ψ j β M c ↔ T ∈ goodForms θ h om ψ j β M ∧
      ∀ P d R, Hecke₂ (D.sp.W j) (levP0 pb ψ j β) (chiP0 pb ψ j β) (badPl D) P d R →
        ∀ v, heckeLin (D.sp.W j) R (T v) = c P d • T v := by
  constructor
  · exact fun hT => ⟨hT.2, ((mem_partFull θ M _ _ _ c T).1 hT.1).2⟩
  · exact fun hT => ⟨(mem_partFull θ M _ _ _ c T).2 ⟨hT.1.1, hT.2⟩, hT.1⟩
end GlobalTheory.IndefiniteRowSideFullHecke.GoodIdempotentBadPlaces
