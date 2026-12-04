-- Prove2me | Theorems.hex_22.hex_1a.Thm_Formalism_L2_SG_Pf_KernelOfEmbedding_iotaKer_core
-- name    : Formalism.L2.SG.Pf.KernelOfEmbedding.iotaKer_core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:53:39.557328+00:00
-- url     : https://prove2.me/theorems/221acb68-1228-516d-b028-9a0f4282e09e
-- title:
--   Kernel Of Embedding: iota Ker core
-- statement:
--   The Kernel Of Embedding construction uses the iota Ker core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/IotaKerCore.lean#L118-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/IotaKerCore.lean#L118-L175

import Mathlib
import Definitions.hex_be.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ToTermAct
import Definitions.hex_aa.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_IotaKerCore
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.PackageTie2 Formalism.L2.SG.NormCut Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf.unitaryCongruence
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KernelOfEmbedding
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}

theorem Formalism.L2.SG.Pf.KernelOfEmbedding.iotaKer_core (hN : Formalism.L2.SG.PoincareInHH.Cut.NeatKu X u' Y.hK) (hIR : Formalism.L2.SG.Pf.SatGramRep.IotaRepC)
    (s₁ s₂ t₁ t₂ : TT Y u u') (n₁ n₂ m₁ m₂ c₁ c₂ : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hs2 : s₂.lam = s₁.lam) (ht1 : t₁.lam = s₁.lam) (ht2 : t₂.lam = s₁.lam)
    (hs2' : s₂.lam' = s₁.lam') (ht1' : t₁.lam' = s₁.lam') (ht2' : t₂.lam' = s₁.lam')
    (hn₁ : n₁ ∈ NLam s₁.lam (lf D (X.Fu u))) (hn₂ : n₂ ∈ NLam s₁.lam (lf D (X.Fu u)))
    (hm₁ : m₁ ∈ NLam s₁.lam s₁.frame) (hm₂ : m₂ ∈ NLam s₁.lam s₂.frame)
    (hc₁ : c₁ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (hc₂ : c₂ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT)
    (hg₁ : Formalism.HermitianLatticesTheory.gmap c₁ s₁.lam' = s₁.lam') (hg₂ : Formalism.HermitianLatticesTheory.gmap c₂ s₁.lam' = s₁.lam')
    (he₁ : ∀ a, c₁ ((X.Fu u').e a) = (X.Fu u').e a) (he₂ : ∀ a, c₂ ((X.Fu u').e a) = (X.Fu u').e a)
    (hz₁ : c₁ (X.Fu u').z = (X.Fu u').z) (hz₂ : c₂ (X.Fu u').z = (X.Fu u').z)
    (hl₁ : t₁.lin = n₁ * m₁ * s₁.lin * c₁) (hl₂ : t₂.lin = n₂ * m₂ * s₂.lin * c₂)
    (hι : iotaOf Y.TR (Y.cs u) (Y.cs u') s₁ = iotaOf Y.TR (Y.cs u) (Y.cs u') s₂)
    (hι' : iotaOf Y.TR (Y.cs u) (Y.cs u') t₁ = iotaOf Y.TR (Y.cs u) (Y.cs u') t₂) :
    ∀ x ∈ orth (VS D) (X.Fu u').X, (c₂ * c₁⁻¹) x - x ∈ (X.Fu u').X := by sorry
