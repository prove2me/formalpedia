-- Prove2me | Theorems.hex_24.hex_87.Thm_P2M_Formalism_MainNotions_N_KFin_kapG_mem__32c5f3b0e984
-- name    : P2M_Formalism_MainNotions_N_KFin_kapG_mem__32c5f3b0e984
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:40:33.007278+00:00
-- url     : https://prove2.me/theorems/2487a1fb-622c-5422-a5cf-69d0ad7c79b8
-- title:
--   P2 M Formalism Main Notions N KFin kap G mem  32c5f3b0e984: P2 M Formalism Main Notions N KFin kap G mem  32c5f3b0e984
-- statement:
--   The P2 M Formalism Main Notions N KFin kap G mem  32c5f3b0e984 construction uses the P2 M Formalism Main Notions N KFin kap G mem  32c5f3b0e984 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemImageOfTensorSum.lean#L111-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemImageOfTensorSum.lean#L111-L117

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KFin
open Formalism.NG
variable {O : Type} [CommRing O] [IsDomain O] {Γ : Type} [Group Γ]
  {L : Type} [AddCommGroup L] [Module O L]
  {V : Type} [AddCommGroup V] [Module O V] [Module (FractionRing O) V] [IsScalarTower O (FractionRing O) V]
  {M : Type} [AddCommGroup M] [Module O M]
  (ρL : Representation O Γ L) (ρV : Representation O Γ V) (ρM : Representation O Γ M)
  (iL : L →ₗ[O] V) (qV : V →ₗ[O] M) (Zf : Submodule (FractionRing O) (Γ → V))

theorem P2M_Formalism_MainNotions_N_KFin_kapG_mem__32c5f3b0e984 (j : ℕ) (a : Fin j) : Submodule.mkQ _ (kapG ρL iL Zf j a) ∈ FfG ρL iL Zf := by sorry

alias «Formalism».«MainNotions».«N».«KFin».«kapG_mem'» := P2M_Formalism_MainNotions_N_KFin_kapG_mem__32c5f3b0e984
