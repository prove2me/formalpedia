-- Prove2me | Theorems.hex_48.hex_a9.Thm_YangMills_SpectralAudit_PvmCounterexample_badPVM_admits_data
-- name    : YangMills.SpectralAudit.PvmCounterexample.badPVM_admits_data
-- status  : Disproved
-- author  : @Meshaal Alenezi
-- created : 2026-12-18T08:06:46.760778+00:00
-- url     : https://prove2.me/theorems/48a99eb9-d266-5e7b-a340-94312e42e8b9
-- title:
--   Whether the modified PVM admits all-set spectral data
-- statement:
--   Let $\operatorname{badPVM}$ be the projection-valued measure on the one-dimensional Hilbert space $\mathbb C$ obtained by replacing the value of a genuine PVM at one Borel-nonmeasurable set by $2I$. The modifying value is invisible to the measurable-set PVM laws. This problem asks whether the resulting projection assignment can nevertheless be the projection field of an instance of the existing all-set spectral-data structure:
--
--   $$\exists D\in\operatorname{PVM.Data}(\mathbb C),\qquad E_D=\operatorname{badPVM.proj}.$$
--
--   Here $E_D$ is the projection field $\mathbb R\supseteq A\mapsto E_D(A)$ of $D$, and no restriction to Borel sets is imposed. The quantified assertion is exactly the displayed existence claim; any disagreement between the measurable-only PVM laws and the all-set data interface must be resolved by the proof or disproof.
-- source:
--   Original auxiliary construction, not a theorem quoted from an external paper. It uses the real projection-valued measure interface and normal continuous functional calculus of Ezzeri Esa, lean-spectral-theory, revision d19e279f0ab244657f02ce678e8d67fa69e2f407, https://github.com/savarin/lean-spectral-theory/tree/d19e279f0ab244657f02ce678e8d67fa69e2f407/Spectral/PVM . The construction and nonmeasurable-set cardinality argument are in the separately published YangMillsPvmCounterexample_Defs bundle; the target takes no added measurability assumption beyond those in that bundle.

import Definitions.hex_f1.hex_f2.Def_YangMillsPvmCounterexample_Defs

open scoped Cardinal BigOperators ComplexConjugate
open Cardinal Function Set MeasureTheory
open YangMills.SpectralAudit.PvmCounterexample

theorem YangMills.SpectralAudit.PvmCounterexample.badPVM_admits_data :
    ∃ D : YangMills.SpectralAudit.PVM.Data ℂ, D.E = badPVM.proj := by sorry
