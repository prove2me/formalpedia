-- Prove2me | solution 1 for PositivityTheory.ThK.PT.resEtaPow_loc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:29:33.450387+00:00
-- url     : https://prove2.me/submissions/ed06b57b-5874-4a25-8572-4a135642d28c

import Definitions.hex_8e.hex_bc.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleAlg
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_21.hex_24.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleLoc
import Theorems.hex_c1.hex_cf.Thm_GlobalTheory_IdeleNormChar_normSign_eq_one_iff
import Theorems.hex_f2.hex_38.Thm_GlobalTheory_LFun_normSign_localIdele
import Theorems.hex_f2.hex_0f.Thm_GlobalTheory_QuadSymbol_eta_eq_one_iff
import Theorems.hex_6e.hex_ad.Thm_PositivityTheory_ThK_PT_loc_algebraMap
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.PT
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (IsInertAt)
open Neutral.B1 (localIdele)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}
theorem solution (h2 : Module.finrank F E = 2) {χ : Chr F E} {m : ℕ}
    (hχ : ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range χ m) {χv : (Ev E v)ˣ →* Circle} (H : IsLocChar χ v χv) :
    ResEtaPow (R := Fv F v) ⊥ χv m := fun a => by
  classical
  have : Algebra.IsQuadraticExtension F E := { finrank_eq_two' := h2 }
  have key : ∀ a : (AF F)ˣ, GlobalTheory.IdeleNormChar.normSign E a = 1 ↔
      a ∈ (Units.map (algebraMap F (AF F)).toMonoidHom).range ⊔
        (Units.map (Algebra.norm (AF F) : AF F ⊗[F] E →* AF F)).range := fun a => by
    rw [GlobalTheory.IdeleNormChar.normSign_eq_one_iff, Subgroup.mem_sup]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨_, ⟨t, rfl⟩, _, ht, mul_div_cancel _ _⟩
    · rintro ⟨_, ⟨t, rfl⟩, z, hz, rfl⟩
      exact ⟨t, (mul_div_cancel_left _ z).symm ▸ hz⟩
  rw [loc_algebraMap H, hχ]
  refine if_congr ?_ rfl rfl
  rw [← key, normSign_localIdele, GlobalTheory.QuadSymbol.eta_eq_one_iff, bot_sup_eq]
  rfl
