-- Prove2me | Theorems.hex_3d.hex_16.Thm_GlobalTheory_InvColim_colim_equiv
-- name    : GlobalTheory.InvColim.colim_equiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:53:57.475518+00:00
-- url     : https://prove2.me/theorems/3d16316f-89f1-5dc6-916b-29971f17696e
-- title:
--   Inv Colim: colim equiv
-- statement:
--   The Inv Colim construction uses the colim equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvIsoOfLocalTateDuality.lean#L17-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvIsoOfLocalTateDuality.lean#L17-L83

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_b9.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatInvIsoOfLocalTateDualityCyclotomicTwistStatement
import Definitions.hex_ba.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H2TwistFromOpenUnionStatement
import Definitions.hex_9a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapH2SubtypeInjectiveStatement
import Definitions.hex_12.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowPSmulMemOneFractionRingStatement
import Definitions.hex_4e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFGTopPPowInverseLatticeStatement
import Definitions.hex_b3.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvIsoOfLocalTateDuality
import Theorems.hex_3c.hex_b8.Thm_GlobalTheory_TateTop_Gen_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2
open Formalism.NG (KO)
noncomputable section
open GlobalTheory GlobalTheory.InvColim

theorem GlobalTheory.InvColim.colim_equiv {O : Type} [CommRing O] [TopologicalSpace O] {G : Type} [Group G] [TopologicalSpace G]
    [CompactSpace G] {ε : G →* Oˣ} (Θ : NatInv ε (fun M _ _ _ => IsFGTop O M))
    {M : Type} [AddCommGroup M] [Module O M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousSMul O M] (N : ℕ → Submodule O M) (hmono : Monotone N)
    (hopen : ∀ n, IsOpen (N n : Set M)) (hcov : ∀ x, ∃ n, x ∈ N n) (hfg : ∀ n, IsFGTop O (N n)) :
    ∃ e : H2 (twist ε M) ≃ₗ[O] M, ∀ n (z : H2 (twist ε (N n))),
      e (mapH2 (twist ε (N n)) (twist ε M) (N n).subtype continuous_subtype_val
        (twist_map ε (N n).subtype) z) = Θ.θ (N n) (hfg n) z := by sorry
