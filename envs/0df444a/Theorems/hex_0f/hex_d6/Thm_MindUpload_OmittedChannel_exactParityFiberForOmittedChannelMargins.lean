-- Prove2me | Theorems.hex_0f.hex_d6.Thm_MindUpload_OmittedChannel_exactParityFiberForOmittedChannelMargins
-- name    : MindUpload.OmittedChannel.exactParityFiberForOmittedChannelMargins
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T00:30:07.033125+00:00
-- url     : https://prove2.me/theorems/0fd60aad-34a6-5b04-ad76-130d2cb5aa92
-- title:
--   Exact hidden joint counts from all leave-one-channel-out histograms
-- statement:
--   A synthetic benchmark records binary detection flags on a fixed finite set $I$ of channels on the same trials. For each channel separately, the release includes the joint histogram with that channel omitted, but it does not include the full joint histogram. For a subset $S\subseteq I$, the cell indexed by $S$ counts trials where exactly those channels were positive. The retained marginal for channel $i\notin S$ is the sum of the two cells indexed by $S$ and $S\cup\{i\}$.
--
--   Suppose an integer table $R$ attains the reported marginal sums; it may have negative cells and need not correspond to data. Prove that a table $C$ is a nonnegative integer completion with those same margins if and only if a single integer $d$ satisfies
--   $$
--   C_S=R_S+(-1)^{|S|}d\ge0\qquad\text{for every }S\subseteq I.
--   $$
--   For nonempty $I$, this means compatible tables exist precisely when the integer interval from the even- and odd-cardinality cell constraints is nonempty. This is a compatibility audit for aggregated flags from the same aligned trials. It neither assumes independence nor says that matching lower-order marginals establishes agreement of the full joint distribution. If no signed reference solving the marginal equations has been found, the problem does not provide one.
-- source:
--   https://mind-upload.com/projects/neurocore/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic

namespace MindUpload.OmittedChannel

def sameOmissionMargins {ι : Type*} [DecidableEq ι]
    (C R : Finset ι → ℤ) : Prop :=
  ∀ (s : Finset ι) (i : ι), i ∉ s →
    C s + C (insert i s) = R s + R (insert i s)

theorem exactParityFiberForOmittedChannelMargins
    {ι : Type*} [DecidableEq ι] (C R : Finset ι → ℤ) :
    ((∀ s, 0 ≤ C s) ∧ sameOmissionMargins C R) ↔
      ∃ d : ℤ, ∀ s : Finset ι,
        C s = R s + (-1 : ℤ)^s.card * d ∧ 0 ≤ R s + (-1 : ℤ)^s.card * d := by sorry

end MindUpload.OmittedChannel
