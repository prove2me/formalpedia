-- Prove2me | Theorems.hex_43.hex_76.Thm_PositivityTheory_Gud_Symm_Pf_nonempty_equiv_prodIrr_of_eq
-- name    : PositivityTheory.Gud.Symm.Pf.nonempty_equiv_prodIrr_of_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:52:35.010495+00:00
-- url     : https://prove2.me/theorems/43760820-c773-5d08-8180-8c86d849bca7
-- title:
--   Pf: nonempty equiv prod Irr of eq
-- statement:
--   The Pf construction uses the nonempty equiv prod Irr of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/GenericUnitaryDual/PS_conj.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/GenericUnitaryDual/PS_conj.lean#L75-L78

import Mathlib
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_9f.hex_02.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_LSegJacquet
import Definitions.hex_a7.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ConjDual
import Definitions.hex_22.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ConjProd
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
import Definitions.hex_46.hex_25.Def_BuildAid_D4
import Definitions.hex_80.hex_c7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PS_conj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open PositivityTheory PositivityTheory.Gud PositivityTheory.Gud.Symm PositivityTheory.Gud.Symm.Pf
open PositivityTheory.RgGu.NR (ConjEquiv)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
attribute [local semireducible] CjB ctr IU

theorem PositivityTheory.Gud.Symm.Pf.nonempty_equiv_prodIrr_of_eq {h N : ℕ} {z y : Fin h → IrrGL k} (e : z = y) (hz : ∑ a, (z a).1 = N)
    (hy : ∑ a, (y a).1 = N) : Nonempty ((prodIrr z hz).Equiv (prodIrr y hy)) := by sorry
