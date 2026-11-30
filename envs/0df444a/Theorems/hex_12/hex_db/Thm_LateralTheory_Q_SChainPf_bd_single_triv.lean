-- Prove2me | Theorems.hex_12.hex_db.Thm_LateralTheory_Q_SChainPf_bd_single_triv
-- name    : LateralTheory.Q.SChainPf.bd_single_triv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:44:23.849073+00:00
-- url     : https://prove2.me/theorems/12dbca8e-4107-50e5-88cc-df7e1fd57666
-- title:
--   SChain Pf: bd single triv
-- statement:
--   The SChain Pf construction uses the bd single triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SChainPf.lean#L99-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SChainPf.lean#L99-L105

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_7e.hex_5f.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SChainPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.ZK
open LateralTheory LateralTheory.Q LateralTheory.Q.SChainPf
variable {A : Type} [CommRing A]

theorem LateralTheory.Q.SChainPf.bd_single_triv {G : Type} [Group G] [Subsingleton G] (m : ℕ) (g : Fin (m + 1) → G)
    (h : Fin m → G) (a : A) : bd A G m (Finsupp.single g a) = Finsupp.single h ((1 + S (m + 1)) * a) := by sorry
