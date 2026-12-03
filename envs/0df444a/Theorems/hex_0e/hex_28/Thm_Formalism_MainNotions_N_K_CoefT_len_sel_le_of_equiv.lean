-- Prove2me | Theorems.hex_0e.hex_28.Thm_Formalism_MainNotions_N_K_CoefT_len_sel_le_of_equiv
-- name    : Formalism.MainNotions.N.K.CoefT.len_sel_le_of_equiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:41:01.964952+00:00
-- url     : https://prove2.me/theorems/0e28294a-21f2-518e-baff-1f87c69298d2
-- title:
--   Coef T: len sel le of equiv
-- statement:
--   The Coef T construction uses the len sel le of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/H1MapMemLocallyConstant.lean#L80-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/H1MapMemLocallyConstant.lean#L80-L118

import Definitions.hex_d3.hex_3f.Def_Formalism_AdmissibleDesigns_BlockTwistedCyclotomic
import Definitions.hex_3e.hex_99.Def_Formalism_AdmissibleDesigns_H1MapMemLocallyConstant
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
open Finset IsLocalRing Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.GaloisCohomology
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.CoefT
open Formalism.MainNotions.N.K.ShaT
variable {R S G M M' : Type} [CommRing R] [CommRing S] [Algebra S R] [Group G] [TopologicalSpace G]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M] [AddCommGroup M'] [Module S M']

theorem Formalism.MainNotions.N.K.CoefT.len_sel_le_of_equiv (ρ : Representation R G M) (ρ' : Representation S G M') {ι : Type} [Fintype ι]
    (Φ : M ≃ₗ[S] (ι → M')) (hΦ : ∀ g m j, Φ (ρ g m) j = ρ' g (Φ m j)) {V VS : Type} (J : V → Subgroup G)
    (JS : VS → Subgroup G) (D : ℕ → Subgroup G) (Iq : ∀ w, Subgroup (D w)) (qs P : Finset ℕ) :
    Module.length S ↥(selRep2 ρ J JS D (Fsha ρ D Iq qs) P) ≤
      (Fintype.card ι : ℕ∞) * Module.length S ↥(selRep2 ρ' J JS D (Fsha ρ' D Iq qs) P) := by sorry
