-- Prove2me | Theorems.hex_24.hex_6c.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstFin_isSmModOn_add_9256bffbb391
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstFin_isSmModOn_add_9256bffbb391
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:30:05.048479+00:00
-- url     : https://prove2.me/theorems/246c0240-f11c-544e-8906-668bb91f6a91
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Const Fin is Sm Mod On add 9256bffbb391: P2 M Global Theory Companion Theory Hypotheses  Const Fin is Sm Mod On add 9256bffbb391
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Const Fin is Sm Mod On add 9256bffbb391 construction uses the P2 M Global Theory Companion Theory Hypotheses  Const Fin is Sm Mod On add 9256bffbb391 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/MemFormsOnOfMemSpan.lean#L45-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/MemFormsOnOfMemSpan.lean#L45-L72

import Mathlib
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Definitions.hex_e8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfIsSmoothModerate
import Definitions.hex_b3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GodementSectionSmoothBounded
import Definitions.hex_65.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RderMemAutFormsCuspForms
import Definitions.hex_58.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstAlongCocompactUniqueStages
import Definitions.hex_f8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdParEqFlag
import Definitions.hex_9b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicColumnsExtendWitt
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_be.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemFormsOnOfMemSpan
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev
variable {D : D7}
variable {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D} {m : ℕ}
  {X Y : Matrix (Fin V.rank) (Fin m) D.host.E} {S : Finset (Fin m)} {U : Subgroup (GA D V)}
  {ε : D.what₂.Tau → Fin V.rank → Bool} {fr : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ}
  {W : D.what₂.Tau → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module ℂ (W τ)]
  {ρ : ∀ τ, Representation ℂ (Formalism.REAL.KG (ε τ)) (W τ)} {c : D.what₂.Tau → ℕ → ℂ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstFin_isSmModOn_add_9256bffbb391 {Γ : Set (GA D V)} {f g : GA D V → ℂ} (hf : IsSmModOn D.sp.cm.sig V.gram Γ f)
    (hg : IsSmModOn D.sp.cm.sig V.gram Γ g) : IsSmModOn D.sp.cm.sig V.gram Γ (f + g) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«ConstFin».«isSmModOn_add» := P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstFin_isSmModOn_add_9256bffbb391
