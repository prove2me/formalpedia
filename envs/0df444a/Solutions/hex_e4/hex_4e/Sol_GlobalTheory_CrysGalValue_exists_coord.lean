-- Prove2me | solution 1 for GlobalTheory.CrysGalValue.exists_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:22:12.541483+00:00
-- url     : https://prove2.me/submissions/a5f3dc93-2293-4102-9f72-f5f8418a1b0a

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_aa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleBasisOfFCrystal
import Definitions.hex_57.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisMatrixEqCrystalChangeOfBasisValue
import Theorems.hex_0c.hex_77.Thm_GlobalTheory_CrysGalValue_induction_bc
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.CrysGalValue
variable {A B M N : Type} [CommRing A] [CommRing B] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
  {f : A →+* B} {u : M →ₛₗ[f] N}
variable {R S ι : Type} [CommRing R] [CommRing S]
namespace GlobalTheory.CrysGalValue
theorem _root_.solution (h : SemiBC u) (π : R →+* S) (hπ : Function.Injective π) (i : B → R) (J : N →+ (ι → S))
    (hJ : ∀ (b : B) y, J (b • y) = π (i b) • J y) (h0 : ∀ x, ∃ c : ι → R, (fun k => π (c k)) = J (u x)) :
    ∃ κ : N →+ (ι → R), ∀ y, (fun k => π (κ y k)) = J y := by
  have key : ∀ y, ∃ c : ι → R, (fun k => π (c k)) = J y := induction_bc h _ h0
    (fun y z ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c + d, by rw [map_add, ← hc, ← hd]; exact funext fun k => map_add π _ _⟩)
    (fun b y ⟨c, hc⟩ => ⟨i b • c, by rw [hJ, ← hc]; exact funext fun k => map_mul π _ _⟩)
  choose κ hκ using key
  refine ⟨AddMonoidHom.mk' κ fun y z => funext fun k => hπ ?_, hκ⟩
  rw [Pi.add_apply, map_add, congrFun (hκ _) k, congrFun (hκ _) k, congrFun (hκ _) k, map_add, Pi.add_apply]
end GlobalTheory.CrysGalValue
