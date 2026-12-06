-- Prove2me | Theorems.hex_24.hex_8e.Thm_GlobalTheory_AdjBlock_side_le
-- name    : GlobalTheory.AdjBlock.side_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:46:50.193782+00:00
-- url     : https://prove2.me/theorems/248ed0ba-4c81-5f74-b7d7-4237c1e8d6ff
-- title:
--   Adj Block: side le
-- statement:
--   The Adj Block construction uses the side le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftsEquivariant.lean#L53-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftsEquivariant.lean#L53-L87

import Mathlib
import Definitions.hex_8b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapRangeAdjointLeBlockSum
import Definitions.hex_7d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsEquivariant
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.L2 Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory GlobalTheory.AdjBlock
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.AdjBlock.side_le {G Pl0 : Type} [Group G] [Fintype G] {V Y : HSp D} {c : CoefA V} {β : GL (Fin V.rank) (EAf D)}
    {L : LevDat D.host.E ℂ V.rank} {pl : Pl0 → Pl D.host.E} {ok : Set Pl0} {S : CSD D.what₂.LL}
    {act : Representation D.what₂.LL G S.Forms} {op : ok × ℕ → Module.End D.what₂.LL S.Forms}
    (B : Bridge.SideReal D V (Bridge.envOf c.coef (levEnvOf V β L pl ok)) S act op fun i => i.2)
    (N : HMod (Bridge.Gf V → c.W))
    (hN : N.Is (Bridge.AdForms (Bridge.ratF V) c.coef.ρ (levEnv V β L).J (levEnv V β L).χ)
      (Bridge.adInner (Bridge.ratF V) (levEnv V β L).J B.pres.y))
    {j : S.Forms →ₛₗ[D.what₂.embLL] N.H} (hj : ∀ x, N.e (j x) = B.pres.extL x)
    (hc : Col.PairComm op) (hs : Col.SplitOver op) {q : Pl0 → ℕ} (hq : ∀ P : ok, 0 < q P) {t n : ℕ}
    {bl : List (ok → D.what₂.LL)} (hV : V.rank = n) (hn : n = Y.rank + bl.length * t)
    (hdeg : ∀ P, op (P, 0) = 1 ∧ ∀ k, V.rank < k → op (P, k) = 0)
    {SY : D.what₂.Tau → SPar} {M : DSModel Y SY} {J : Subgroup (GA D Y)} {H : HMod (MMap M)}
    (hT : HeckeNormal M J H ok pl) (Θ : N.H →ₗ[ℂ] H.H) (s : ok → ℂ)
    (hup : ∀ f : Pl0 → ℂ[X], (∀ P ∈ ok, (f P).natDegree ≤ Y.rank) → ∀ e : H.H, H.e e ∈ hPart M J ok pl q f →
      IsDefEig V (levEnv V β L).J ok pl q (fun P => (f P).comp (C (s P) * X) *
        ((bl.map fun ν => Col.blockPoly (ν P) (q P) t).prod).map D.what₂.embLL) (N.e (LinearMap.adjoint Θ e))) :
    (LinearMap.range (LinearMap.adjoint Θ)).comap j ≤ Col.blockSum n (fun P : ok => q P) t bl op := by sorry
