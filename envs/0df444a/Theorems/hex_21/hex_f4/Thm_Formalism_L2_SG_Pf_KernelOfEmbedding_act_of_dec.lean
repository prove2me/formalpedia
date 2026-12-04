-- Prove2me | Theorems.hex_21.hex_f4.Thm_Formalism_L2_SG_Pf_KernelOfEmbedding_act_of_dec
-- name    : Formalism.L2.SG.Pf.KernelOfEmbedding.act_of_dec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:49:28.035973+00:00
-- url     : https://prove2.me/theorems/21f45327-e6b6-5d03-9f9e-3ed864c7f5a3
-- title:
--   Kernel Of Embedding: act of dec
-- statement:
--   The Kernel Of Embedding construction uses the act of dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/IotaKerCore.lean#L25-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/IotaKerCore.lean#L25-L99

import Mathlib
import Definitions.hex_be.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ToTermAct
import Definitions.hex_aa.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_IotaKerCore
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

theorem Formalism.L2.SG.Pf.KernelOfEmbedding.act_of_dec (hN : Formalism.L2.SG.PoincareInHH.Cut.NeatKu X u' Y.hK) (q : {Λ // Λ ∈ Y.what₂ u'})
    {s s' : TT Y u u'} (hq : s.lam' = q.1) (hl : s.lam = s'.lam) (hl' : s.lam' = s'.lam')
    {n ν c : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hn : n ∈ NLam s.lam (lf D (X.Fu u)))
    (hν : ν ∈ NLam s.lam' (lf D (X.Fu u'))) (hc : c ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT)
    (hg : Formalism.HermitianLatticesTheory.gmap c s.lam' = s.lam') (hfix : ∀ a, c ((X.Fu u').fvec a) = (X.Fu u').fvec a)
    (he : s'.lin = n * s.lin * ν * c) :
    ∃ γ : Formalism.L2.SG.Pf.Act.GamL (Y.cs u') q, s' = act Y q γ s ∧
      ∀ y ∈ perpS (VS D) (X.Fu u').X, c y - (Formalism.L2.SG.Pf.Act.isoG γ.1)⁻¹ y ∈ (X.Fu u').X := by sorry
