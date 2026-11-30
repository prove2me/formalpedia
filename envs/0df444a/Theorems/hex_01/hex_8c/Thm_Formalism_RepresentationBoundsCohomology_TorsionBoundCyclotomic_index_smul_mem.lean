-- Prove2me | Theorems.hex_01.hex_8c.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_index_smul_mem
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.index_smul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:57:21.930561+00:00
-- url     : https://prove2.me/theorems/018ca11b-5a30-4913-b73b-1db3d1f6a687
-- title:
--   Torsion Bound Cyclotomic: index smul mem
-- statement:
--   The Torsion Bound Cyclotomic construction uses the index smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/InverseOperatorFromInjectivity.lean#L54-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/InverseOperatorFromInjectivity.lean#L54-L72

import Definitions.hex_f5.hex_2a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MinimalExponentAttained
import Definitions.hex_11.hex_5b.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_DevTorsion
import Definitions.hex_0f.hex_09.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_InverseOperatorFromInjectivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.index_smul_mem {A : Type} [AddCommGroup A] [Module ℤ_[ℓ] A] (S : Submodule ℤ_[ℓ] A) (d : ℕ)
    (hd : d ≠ 0) (x : A) (h : d • x ∈ S) : ((ℓ : ℤ_[ℓ]) ^ padicValNat ℓ d) • x ∈ S := by sorry
