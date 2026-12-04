-- Prove2me | solution 1 for GlobalTheory.GoodLat.Road.mjFull_of_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:54:11.706149+00:00
-- url     : https://prove2.me/submissions/43df0092-cba5-417d-bd00-2e4ed7b12794

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_8e.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SupremumLattice
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LMLatOfLIntegral
import Definitions.hex_dd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MLatAnyLevelOfFullLattice
import Theorems.hex_b7.hex_1d.Thm_GlobalTheory_GoodLat_isLattice_Mcoord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLat GlobalTheory.GoodLat.Road
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.SupremumLattice
variable {LL Ks : Type} [Field LL] [NumberField LL] [Field Ks] [NumberField Ks] [Algebra Ks LL]
variable {WL : Type} [AddCommGroup WL] [Module LL WL] [Module Ks WL] [IsScalarTower Ks LL WL]
  [Module (𝓞 LL) WL] [IsScalarTower (𝓞 LL) LL WL] [Module (𝓞 Ks) WL] [IsScalarTower (𝓞 Ks) Ks WL]
variable {W : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
variable {G : Type} [Group G] [Fintype G]
namespace GlobalTheory.GoodLat.Road
theorem _root_.solution (A : FormsL LL Ks WL W G) (hK : A.IsKsForm) (hM : A.MKFull) (J0 : Subgroup G)
    (lam0 : J0 →* LLˣ) (eC : G → LL) : MjFull A J0 lam0 eC := by
  refine ⟨?_, fun d b hb => isLattice_Mcoord A hK hM J0 lam0 eC b hb.1 fun i =>
    hb.2 ▸ Submodule.subset_span ⟨i, rfl⟩⟩
  obtain ⟨n, b, -, -, -, h3, h4⟩ := hK
  have : FiniteDimensional LL WL := (Module.Basis.mk h3 h4.ge).finiteDimensional_of_finite
  infer_instance
end GlobalTheory.GoodLat.Road
