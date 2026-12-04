-- Prove2me | solution 1 for GlobalTheory.Mem.R3.StdSide.value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:35:39.099647+00:00
-- url     : https://prove2.me/submissions/22c347d2-9b12-492d-be39-74fb299bd0d7

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_6e.hex_94.Def_Formalism_LocalToGlobal_Columns_RowFormsAdelic
import Definitions.hex_06.hex_55.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_InitialDataUntwistedOfModelChoice
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Col Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
open GlobalTheory.Mem GlobalTheory.Mem.Col2
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3
variable {X : Fields} {n : ℕ} [NeZero n] {a : ℕ} {H Γ W : Type} [AddCommGroup W] [Module ℂ W] (σ : X.K →+* ℂ)
  (mat : H → GL (Fin a) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F)) (rat : Γ → GL (Fin a) X.E → Prop) (ρ : Γ → W → W)
namespace GlobalTheory.Mem.R3
namespace StdSide
theorem _root_.solution {ι : Type} {lam : X.Tau → DomWeight n} {rho : GL (Fin n) X.E →* Module.End X.K (VV X.K lam)}
    {SG : ι → Finset (Pl X.E)} {Fm : ι → Type} {val : ∀ t, Fm t → DecoSet X.E n ∅ (SG t) → VV X.K lam} {ad : ∀ t, Fm t → H → W}
    (s : StdSide σ mat rat ρ lam rho SG Fm val ad) :
    ∃ c : VV X.K lam →ₛₗ[σ] W, (LinearIndependent ℂ fun i => c (bVV X.K lam i)) ∧
      ∀ h t, ∃ d : DecoSet X.E n ∅ (SG t), ∀ φ, ad t φ h = c (val t φ d) := by
  obtain ⟨c, -, hr, hli, hc, hx⟩ := s
  refine ⟨c, hli, fun h t => ?_⟩
  obtain ⟨x, hm⟩ := hx h
  exact ⟨_, fun φ => hr hc t φ h x hm⟩
end StdSide
end GlobalTheory.Mem.R3
