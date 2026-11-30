-- Prove2me | solution 1 for MacMahon.winners_distinct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:06:23.53268+00:00
-- url     : https://prove2.me/submissions/d97da410-350d-4348-b8ed-3330c30180fe

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions

set_option autoImplicit true
@[expose] public section
public section
open MacMahon
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace MacMahon
theorem _root_.solution : Function.Injective winner := by decide +kernel
end MacMahon
