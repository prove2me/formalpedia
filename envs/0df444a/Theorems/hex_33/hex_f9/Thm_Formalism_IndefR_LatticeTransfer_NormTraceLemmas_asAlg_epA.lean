-- Prove2me | Theorems.hex_33.hex_f9.Thm_Formalism_IndefR_LatticeTransfer_NormTraceLemmas_asAlg_epA
-- name    : Formalism.IndefR.LatticeTransfer.NormTraceLemmas.asAlg_epA
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:17:57.484043+00:00
-- url     : https://prove2.me/theorems/33f96ea9-1db4-4131-96fc-7f61133e76ad
-- title:
--   Norm Trace Lemmas: as Alg ep A
-- statement:
--   The Norm Trace Lemmas construction uses the as Alg ep A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ExistsStrictHenselianAbsolutelyClosedLocalRing.lean#L131-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ExistsStrictHenselianAbsolutelyClosedLocalRing.lean#L131-L133

import Mathlib
import Definitions.hex_90.hex_1f.Def_Formalism_LocalToGlobal_IndefiniteReal_AllPartsTransfer
import Definitions.hex_8d.hex_17.Def_Lemmata_RankOneOrbitForms_RankOneForm
import Definitions.hex_ad.hex_96.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsStrictHenselianAbsolutelyClosedLocalRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.LatticeTransfer
open Formalism.IndefR.TransferLatticeStatement
open Formalism.IndefR.LatticeTransfer.NormTraceLemmas
variable {K : Type} [Field K] {G : Type} [Group G] [Fintype G]

theorem Formalism.IndefR.LatticeTransfer.NormTraceLemmas.asAlg_epA (H : Subgroup G) (χ : H →* (𝓞 K)ˣ) {V : Type} [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) : ρ.asAlgebraHom (epA H χ) = epP H χ ρ := by sorry
